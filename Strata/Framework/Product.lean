module

public import Strata.Framework.Canonical
public import Strata.Framework.Involution
public import Strata.Framework.ProductSpec
public import Strata.Core.Order
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Product: canonical forms for `G = P × K`

For a direct product `G = P × K`, the orbit of `a` is the union over
`t ∈ K` of the `P`-orbits of `t • a`, so the canonical form splits:

  `κ (P × K) a = min over t ∈ K of κ_P (t • a)`.

This is the structural part of the Product Theorem, here for **any** `P` and `K`: it needs neither
`P = S_r` nor `K = ℤ/2`, nor that the factors commute. For `K = ℤ/2` it
becomes `κ a = min (κ_P a) (κ_P (v • a))`.

The cost of `κ` is then `|K|` times the cost of `κ_P`. For `P = S_r`
(JAM) `κ_P` sorts the columns; for `P` cyclic or dihedral (square cells)
it is a least-rotation problem.

## Main definitions

- `κP P K a`: the canonical form under the first factor alone, the
  minimum of `{(p, 1) • a | p ∈ P}`.
- `LinearOrder (S.Chain n)`: chains of a columnar spec are ordered
  lexicographically, from `Core/Order.lean`.

## Main results

- **`κ_prod`**: `κ (P × K) a = univ.inf' (fun t => κP P K ((1, t) • a))`.
- `Z2.inf'_eq_min`: an infimum over `ℤ/2` is `min (f 1) (f v)`.
- **`κ_sub`**: for any subgroup `N` and `T` with `G = N · T`,
  `κ a = min_{t ∈ T} κ_N (t • a)` (one group `G`, ADR-0016).
- **`κ_prod_Z2`**: for `K = ℤ/2`, `κ a = min (κP a) (κP (v • a))`.
- `ColumnarSpec.κ_eq_iff`: the Canonical Form Theorem for the chains of any columnar
  spec; `ProductSpec.κ_eq_iff`, its product case.

## References

- [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
- Replaced the legacy JAM-only `KappaOptimal.lean` (removed, ADR-0012).
-/

@[expose] public section

namespace Strata.Framework

section Product

variable (P K : Type*) {X : Type*} [Group P] [Group K] [Fintype P] [Fintype K]
  [MulAction (P × K) X] [LinearOrder X]

/-- The canonical form under the first factor `P` alone. -/
def κP (a : X) : X :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : P => ((p, 1) : P × K) • a)

variable {P K}

omit [Fintype K] in
lemma κP_le (a : X) (p : P) : κP P K a ≤ ((p, 1) : P × K) • a :=
  Finset.inf'_le _ (Finset.mem_univ p)

omit [Fintype P] [Fintype K] [LinearOrder X] in
lemma smul_one_smul (p : P) (t : K) (a : X) :
    ((p, 1) : P × K) • (((1, t) : P × K) • a) = ((p, t) : P × K) • a := by
  rw [smul_smul, Prod.mk_mul_mk, mul_one, one_mul]

/-- **The Product Theorem (structural form), for any `P` and `K`**: the
canonical form under `P × K` is the minimum over `t ∈ K` of the
canonical forms under `P` of the `t`-translates. -/
theorem κ_prod (a : X) :
    κ (P × K) a =
      Finset.univ.inf' Finset.univ_nonempty (fun t : K => κP P K (((1, t) : P × K) • a)) := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun t _ => Finset.le_inf' _ _ fun p _ => ?_
    rw [smul_one_smul]
    exact κ_le a (p, t)
  · obtain ⟨⟨p, t⟩, hg⟩ := exists_smul_eq_κ (G := P × K) a
    rw [← hg, ← smul_one_smul]
    exact (Finset.inf'_le _ (Finset.mem_univ t)).trans (κP_le _ p)

end Product

section Subgroup

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X] [LinearOrder X]

/-- The canonical form under a subgroup `N` alone, the minimum of
`{n • a | n ∈ N}`. -/
def κN (N : Subgroup G) [DecidablePred (· ∈ N)] (a : X) : X :=
  (Finset.univ.filter (· ∈ N)).inf' ⟨1, by simp [N.one_mem]⟩ (fun n => n • a)

lemma κN_le (N : Subgroup G) [DecidablePred (· ∈ N)] (a : X) {n : G} (hn : n ∈ N) :
    κN N a ≤ n • a :=
  Finset.inf'_le _ (by simpa using hn)

/-- **The Product Theorem for a subgroup**: if `G = N · T`, the canonical
form under `G` is the minimum over `t ∈ T` of the canonical forms under
`N` of the `t`-translates. For a product `G = P × K`, take `N = P × 1`
and `T = 1 × K` (`κ_prod`); in general `N` is usually the kernel of the
layer action (the in-plane symmetries) and `T` a set of representatives
of the stackings. -/
theorem κ_sub (N : Subgroup G) [DecidablePred (· ∈ N)] (T : Finset G) (hT : T.Nonempty)
    (hcov : ∀ g : G, ∃ n ∈ N, ∃ t ∈ T, g = n * t) (a : X) :
    κ G a = T.inf' hT (fun t => κN N (t • a)) := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun t _ => Finset.le_inf' _ _ fun n _ => ?_
    rw [smul_smul]
    exact κ_le a (n * t)
  · obtain ⟨g, hg⟩ := exists_smul_eq_κ (G := G) a
    obtain ⟨n, hn, t, ht, rfl⟩ := hcov g
    rw [← hg, mul_smul]
    exact (Finset.inf'_le _ ht).trans (κN_le N _ hn)

end Subgroup

section Z2

/-- An infimum over `ℤ/2` is the minimum of the two values. -/
lemma Z2.inf'_eq_min {α : Type*} [LinearOrder α] (f : Multiplicative (ZMod 2) → α) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 1) (f Z2.v) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ _)) (Finset.inf'_le _ (Finset.mem_univ _))
  · refine Finset.le_inf' _ _ fun t _ => ?_
    rcases Z2.eq_one_or_eq_v t with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

variable {P X : Type*} [Group P] [Fintype P] [MulAction (P × Multiplicative (ZMod 2)) X]
  [LinearOrder X]

/-- **The Product Theorem for `K = ℤ/2`**: `κ a = min (κ_P a) (κ_P (v • a))`.
For JAM (`P = S₃`) this is
`κ(a) = min(κ_{S₃}(a), κ_{S₃}(v · a))`. -/
theorem κ_prod_Z2 (a : X) :
    κ (P × Multiplicative (ZMod 2)) a =
      min (κP P (Multiplicative (ZMod 2)) a) (κP P (Multiplicative (ZMod 2)) (((1, Z2.v) : P × Multiplicative (ZMod 2)) • a)) := by
  rw [κ_prod, Z2.inf'_eq_min, Prod.mk_one_one, one_smul]

end Z2

/-! ## Columnar specs -/

namespace ColumnarSpec

variable (S : ColumnarSpec) {n : ℕ}

/-- Chains of a columnar spec are ordered lexicographically, layer by
layer and site by site (ADR-0003). -/
instance [LinearOrder S.A] : LinearOrder (S.Chain n) :=
  inferInstanceAs (LinearOrder (Core.Chain S.A S.r n))

variable {S} [Fintype S.G] [LinearOrder S.A]

/-- **The Canonical Form Theorem for any columnar spec**: two chains have
the same canonical form iff they are equivalent under `G`. -/
theorem κ_eq_iff (a b : S.Chain n) :
    κ S.G a = κ S.G b ↔ ∃ g : S.G, g • a = b :=
  Framework.κ_eq_iff a b

end ColumnarSpec

namespace ProductSpec

variable (S : ProductSpec) {n : ℕ}

/-- Chains of a columnar spec are ordered lexicographically, layer by
layer and site by site (ADR-0003). -/
instance [LinearOrder S.A] : LinearOrder (S.Chain n) :=
  inferInstanceAs (LinearOrder (Core.Chain S.A S.r n))

variable {S} [Fintype S.P] [Fintype S.K] [LinearOrder S.A]

/-- **The Canonical Form Theorem for a product spec** (`ColumnarSpec.κ_eq_iff`
for `G = P × K`). -/
theorem κ_eq_iff (a b : S.Chain n) :
    κ (S.P × S.K) a = κ (S.P × S.K) b ↔ ∃ g : S.P × S.K, g • a = b :=
  Framework.κ_eq_iff a b

/-- **The Product Theorem for any columnar spec**: the canonical form is the
minimum over the layer group of the canonical forms under the column
group. -/
theorem κ_eq_inf'_κP (a : S.Chain n) :
    κ (S.P × S.K) a =
      Finset.univ.inf' Finset.univ_nonempty
        (fun t : S.K => κP S.P S.K (((1, t) : S.P × S.K) • a)) :=
  κ_prod a

end ProductSpec

end Strata.Framework
