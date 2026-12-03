module

public import Strata.Framework.Bridge
public import Strata.Framework.Product

/-!
# Columns: the column multiset and the Column Theorem for any `r`

The multiset of columns of a chain is invariant under the column group
`P`, whatever `P` is. It is a **complete** invariant of the `P`-action
exactly when `P` realizes every permutation of the sites:

- if `S` is fully symmetric (`P = S_r`), two chains are `G`-equivalent iff
  some `t ∈ K` makes their column multisets equal (the Column Theorem,
  for any `r`);
- conversely, if the column multiset is a complete `P`-invariant and the
  alphabet has `r` distinct tokens, then `S` is fully symmetric.

So the Column Theorem is precisely the `P = S_r` statement; for a proper
subgroup (square or rectangular cells) the complete invariant is the
`P`-orbit of the tuple of columns.

## Main definitions

- `ColumnarSpec.IsSiteSubgroup N`: `N ≤ G` fixes the layers and the tokens.
- `ColumnarSpec.Chain.cols c`, `ProductSpec.Chain.cols c`: the multiset of the `r` columns of `c`.

## Main results

- **`ColumnarSpec.equiv_iff_cols`** (one group `G`): if a site subgroup
  `N` realizes all of `S_r` and `G = N · T`, then
  `(∃ g, g • a = b) ↔ ∃ t ∈ T, cols (t • a) = cols b`.
- `cols_smul_P`: `P` does not change the column multiset (any `P`).
- `exists_cols_eq_of_equiv`: equivalent chains have equal column
  multisets up to some `t ∈ K` (any `P`; the necessary direction).
- `exists_P_of_cols_eq`: for fully symmetric specs, equal column
  multisets come from some `p ∈ P`.
- **`equiv_iff_cols`** (the Column Theorem, any `r`): for fully symmetric specs,
  `(∃ g, g • a = b) ↔ ∃ t ∈ K, cols (t • a) = cols b`.
- **`fullySymmetric_iff_cols_complete`**: given `r` distinct tokens, the
  column multiset is a complete `P`-invariant iff `S` is fully symmetric.

## References

- [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
- Replaced the legacy `ColumnMultisets.lean` (`r = 3`, removed,
  ADR-0012); `Framework/ListPermEquiv.lean` keeps the original `r = 3`
  bridge lemma as a standalone result.
-/

@[expose] public section

namespace Strata.Framework

namespace ColumnarSpec

variable {S : ColumnarSpec} {k : ℕ}

/-- The multiset of the `r` columns of a chain. -/
def Chain.cols (c : S.Chain k) : Multiset (Fin k → S.A) :=
  Finset.univ.val.map c.column

/-- A **site subgroup**: a subgroup of `G` that moves neither the layers
nor the tokens, so that it only relabels the sites (for a product spec,
`P × 1`). -/
structure IsSiteSubgroup (N : Subgroup S.G) : Prop where
  layer : ∀ (k : ℕ), ∀ n ∈ N, S.layerAct k n = 1
  token : ∀ n ∈ N, S.tokenAct n = 1

variable {N : Subgroup S.G}

/-- A site subgroup does not change the column multiset. -/
lemma cols_smul_of_mem (hN : IsSiteSubgroup N) {n : S.G} (hn : n ∈ N) (c : S.Chain k) :
    (n • c).cols = c.cols := by
  unfold Chain.cols
  have h : (n • c).column = c.column ∘ ⇑((S.siteAct n)⁻¹) := by
    funext j i
    rw [column_smul, hN.token n hn, hN.layer k n hn]
    rfl
  rw [h, map_univ_comp_equiv]

variable [DecidableEq S.A]

/-- If a site subgroup realizes every permutation of the sites, chains
with equal column multisets differ by one of its elements. -/
lemma exists_of_cols_eq (hN : IsSiteSubgroup N)
    (hsurj : ∀ σ : Equiv.Perm (Fin S.r), ∃ n ∈ N, S.siteAct n = σ) {a b : S.Chain k}
    (h : a.cols = b.cols) : ∃ n ∈ N, n • a = b := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq h
  obtain ⟨n, hn, hp⟩ := hsurj σ
  refine ⟨n, hn, Chain.ext fun i j => ?_⟩
  rw [smul_apply, hN.token n hn, hN.layer k n hn, inv_one, hp]
  have := congrFun (hσ (σ⁻¹ j)) i
  simp only [Chain.column] at this
  rw [show σ (σ⁻¹ j) = j from Equiv.apply_symm_apply σ j] at this
  rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  exact this.symm

/-- **The Column Theorem for one group `G`**: if a site subgroup `N`
realizes every permutation of the sites and `G = N · T`, two chains are
equivalent iff, after some `t ∈ T`, they have the same multiset of
columns. For a product spec, `N = P × 1` and `T = 1 × K`. -/
theorem equiv_iff_cols (hN : IsSiteSubgroup N)
    (hsurj : ∀ σ : Equiv.Perm (Fin S.r), ∃ n ∈ N, S.siteAct n = σ) (T : Set S.G)
    (hT : ∀ g : S.G, ∃ n ∈ N, ∃ t ∈ T, g = n * t) (a b : S.Chain k) :
    (∃ g : S.G, g • a = b) ↔ ∃ t ∈ T, (t • a).cols = b.cols := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨n, hn, t, ht, rfl⟩ := hT g
    exact ⟨t, ht, by rw [mul_smul, cols_smul_of_mem hN hn]⟩
  · rintro ⟨t, ht, h⟩
    obtain ⟨n, -, hb⟩ := exists_of_cols_eq hN hsurj h
    exact ⟨n * t, by rw [mul_smul, hb]⟩

end ColumnarSpec

namespace ProductSpec

variable {S : ProductSpec} {k : ℕ}

/-- The multiset of the `r` columns of a chain. -/
def Chain.cols (c : S.Chain k) : Multiset (Fin k → S.A) :=
  Finset.univ.val.map c.column

/-- **The column group does not change the column multiset**, for any
`P`: it only relabels the columns. -/
lemma cols_smul_P (p : S.P) (c : S.Chain k) :
    (((p, 1) : S.P × S.K) • c).cols = c.cols := by
  unfold Chain.cols
  have h : (((p, 1) : S.P × S.K) • c).column = c.column ∘ ⇑((S.siteAct p)⁻¹) :=
    funext (column_smul_P S p c)
  rw [h, map_univ_comp_equiv]

/-- **Necessary condition, for any `P`**: equivalent chains have equal
column multisets after some `t ∈ K`. -/
lemma exists_cols_eq_of_equiv {a b : S.Chain k} (h : ∃ g : S.P × S.K, g • a = b) :
    ∃ t : S.K, (((1, t) : S.P × S.K) • a).cols = b.cols := by
  obtain ⟨⟨p, t⟩, rfl⟩ := h
  exact ⟨t, by rw [← smul_one_smul p t a, cols_smul_P]⟩

variable [DecidableEq S.A]

/-- For a fully symmetric spec, chains with equal column multisets differ
by an element of `P`. -/
lemma exists_P_of_cols_eq (hS : S.FullySymmetric) {a b : S.Chain k}
    (h : a.cols = b.cols) : ∃ p : S.P, ((p, 1) : S.P × S.K) • a = b := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq h
  obtain ⟨p, hp⟩ := hS σ
  refine ⟨p, Chain.ext fun i j => ?_⟩
  rw [smul_apply, map_one, map_one, inv_one, hp]
  have := congrFun (hσ (σ⁻¹ j)) i
  simp only [ColumnarSpec.Chain.column] at this
  rw [show σ (σ⁻¹ j) = j from Equiv.apply_symm_apply σ j] at this
  rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  exact this.symm

/-- **The Column Theorem for any number of sites `r`**: in a fully symmetric
columnar `G`-set, two chains are equivalent iff, after some `t ∈ K`,
they have the same multiset of columns. The case `N = P × 1`, `T = 1 × K`
of `ColumnarSpec.equiv_iff_cols`. -/
theorem equiv_iff_cols (hS : S.FullySymmetric) (a b : S.Chain k) :
    (∃ g : S.P × S.K, g • a = b) ↔
      ∃ t : S.K, (((1, t) : S.P × S.K) • a).cols = b.cols := by
  have hN : ColumnarSpec.IsSiteSubgroup (S := S.toSpec) (MonoidHom.inl S.P S.K).range :=
    ⟨fun k _ ⟨_, hp⟩ => hp ▸ map_one (S.layerAct k), fun _ ⟨_, hp⟩ => hp ▸ map_one S.tokenAct⟩
  refine (ColumnarSpec.equiv_iff_cols hN (fun σ => ?_)
    (Set.range fun t : S.K => ((1, t) : S.P × S.K)) (fun g => ?_) a b).trans
    ⟨fun ⟨_, ⟨t, ht⟩, h⟩ => ⟨t, by subst ht; exact h⟩, fun ⟨t, h⟩ => ⟨_, ⟨t, rfl⟩, h⟩⟩
  · obtain ⟨p, hp⟩ := hS σ
    exact ⟨(p, 1), ⟨p, rfl⟩, hp⟩
  · exact ⟨(g.1, 1), ⟨g.1, rfl⟩, (1, g.2), ⟨g.2, rfl⟩, by simp⟩

/-- **The column multiset is a complete `P`-invariant iff `P = S_r`.**
If the alphabet has `r` distinct tokens (an injection `Fin r → A`), then
"equal column multisets ⇒ same `P`-orbit" holds for all chains iff the
spec is fully symmetric. One layer already detects the difference. -/
theorem fullySymmetric_iff_cols_complete (e : Fin S.r → S.A) (he : Function.Injective e) :
    S.FullySymmetric ↔
      ∀ (k : ℕ) (a b : S.Chain k), a.cols = b.cols →
        ∃ p : S.P, ((p, 1) : S.P × S.K) • a = b := by
  refine ⟨fun hS k a b h => exists_P_of_cols_eq hS h, fun H σ => ?_⟩
  let a : S.Chain 1 := Chain.mk fun _ j => e j
  let b : S.Chain 1 := Chain.mk fun _ j => e (σ⁻¹ j)
  have hab : a.cols = b.cols := by
    unfold Chain.cols
    have : b.column = a.column ∘ ⇑σ⁻¹ := rfl
    rw [this, map_univ_comp_equiv]
  obtain ⟨p, hp⟩ := H 1 a b hab
  refine ⟨p, ?_⟩
  have hinv : (S.siteAct p)⁻¹ = σ⁻¹ := by
    ext j
    have := congrArg (fun c : S.Chain 1 => c.rows 0 j) hp
    simp only [smul_apply, map_one, inv_one, Equiv.Perm.one_apply] at this
    exact congrArg Fin.val (he this)
  exact inv_injective hinv

end ProductSpec

end Strata.Framework
