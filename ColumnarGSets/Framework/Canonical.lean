module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Canonical: the canonical representative `κ` for any finite group action

This module proves the paper's Theorem 3.9 (`thm:uniqueness`) in full
generality: for **any** finite group `G` acting on a linearly ordered type
`X`, the minimum of the orbit, `κ G a`, is a complete invariant of the
orbit. Nothing here depends on columns, layers or JAM; the framework
(`Framework/Spec.lean`) and its instances only supply `G`, `X` and the
order.

## Main definitions

- `κ G a`: the minimum of `{g • a | g ∈ G}`, as `Finset.univ.inf'`.
- `κList elems a`: a computable version, folding `min` over an explicit
  list of group elements (paper Def. 4.7, ADR-0004).

## Main results

- `κ_le`, `exists_smul_eq_κ`, `κ_mem_orbit`: `κ G a` is in the orbit of
  `a` and below every element of it.
- `κ_smul`: `κ` is constant on orbits.
- **`κ_eq_iff`**: `κ G a = κ G b ↔ ∃ g, g • a = b` (Theorem 3.9).
- `κ_eq_iff_orbitRel`: the same, stated with Mathlib's `MulAction.orbitRel`.
- `κ_κ`: `κ` is idempotent (it picks a representative).
- **`κList_eq_κ`**: if `elems` contains every element of `G`, then
  `κList elems = κ G`. This is the correctness of the computable `κ`
  (pending in the legacy layer, ADR-0004), now proved once for all
  instances.

## Implementation notes

`κ` is defined with `Finset.inf'` rather than `Finset.min'` of an image:
no `DecidableEq X` is needed, and the order-theoretic lemmas
(`inf'_le`, `le_inf'`, `exists_mem_eq_inf'`) give the proofs directly.
In a linear order `inf'` is the minimum.

## References

- Paper §2 `subsec:canonical`; §4 Def. 4.7 (`def:kappa`), Thm 3.9
  (`thm:uniqueness`).
- [ADR-0004](../../docs/adr/0004-kappa-computable.md),
  [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
- Replaced the legacy JAM-only `Canonical.lean` (removed, ADR-0012).
-/

@[expose] public section

namespace ColumnarGSets.Framework

variable (G : Type*) {X : Type*} [Group G] [Fintype G] [MulAction G X] [LinearOrder X]

/-- **The canonical representative**: the minimum of the orbit of `a`
under `G` (paper Def. 4.7). -/
def κ (a : X) : X :=
  Finset.univ.inf' Finset.univ_nonempty (fun g : G => g • a)

variable {G}

/-- `κ G a` is below every element of the orbit of `a`. -/
lemma κ_le (a : X) (g : G) : κ G a ≤ g • a :=
  Finset.inf'_le _ (Finset.mem_univ g)

/-- `κ G a` is attained: it is `g • a` for some `g`. -/
lemma exists_smul_eq_κ (a : X) : ∃ g : G, g • a = κ G a := by
  obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := G))
    (fun g : G => g • a)
  exact ⟨g, hg.symm⟩

/-- `κ G a` lies in the orbit of `a`. -/
lemma κ_mem_orbit (a : X) : κ G a ∈ MulAction.orbit G a := by
  obtain ⟨g, hg⟩ := exists_smul_eq_κ (G := G) a
  exact ⟨g, hg⟩

/-- `κ G a` is the least element of the orbit of `a`. -/
lemma le_iff_κ_le (a b : X) : b ≤ κ G a ↔ ∀ g : G, b ≤ g • a :=
  ⟨fun h g => h.trans (κ_le a g),
   fun h => Finset.le_inf' _ _ fun g _ => h g⟩

/-- `κ` is constant on orbits. -/
lemma κ_smul (g : G) (a : X) : κ G (g • a) = κ G a := by
  apply le_antisymm
  · obtain ⟨h, hh⟩ := exists_smul_eq_κ (G := G) a
    rw [← hh, show h • a = (h * g⁻¹) • (g • a) by rw [smul_smul, inv_mul_cancel_right]]
    exact κ_le _ _
  · obtain ⟨h, hh⟩ := exists_smul_eq_κ (G := G) (g • a)
    rw [← hh, smul_smul]
    exact κ_le _ _

/-- **Theorem 3.9 (uniqueness of the canonical form)**: two elements have
the same canonical representative if and only if they are in the same
orbit. -/
theorem κ_eq_iff (a b : X) : κ G a = κ G b ↔ ∃ g : G, g • a = b := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_smul_eq_κ (G := G) a
    obtain ⟨g', hg'⟩ := exists_smul_eq_κ (G := G) b
    refine ⟨g'⁻¹ * g, ?_⟩
    rw [mul_smul, hg, h, ← hg', inv_smul_smul]
  · rintro ⟨g, rfl⟩
    exact (κ_smul g a).symm

/-- Theorem 3.9, stated with Mathlib's orbit relation. -/
theorem κ_eq_iff_orbitRel (a b : X) :
    κ G a = κ G b ↔ MulAction.orbitRel G X a b := by
  rw [MulAction.orbitRel_apply, κ_eq_iff, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

/-- `κ` picks a representative: applying it twice changes nothing. -/
lemma κ_κ (a : X) : κ G (κ G a) = κ G a := by
  obtain ⟨g, hg⟩ := exists_smul_eq_κ (G := G) a
  rw [← hg, κ_smul]
  exact hg.symm

/-! ## The computable version -/

/-- The canonical representative computed by folding `min` over an
explicit list of group elements, starting from `a`. -/
def κList (elems : List G) (a : X) : X :=
  elems.foldr (fun g acc => min (g • a) acc) a

omit [Fintype G] in
lemma κList_le (elems : List G) (a : X) {g : G} (hg : g ∈ elems) :
    κList elems a ≤ g • a := by
  induction elems with
  | nil => simp at hg
  | cons h t ih =>
    simp only [κList, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hg with rfl | hg
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hg)

omit [Fintype G] in
lemma exists_smul_eq_κList (elems : List G) (a : X) : ∃ g : G, g • a = κList elems a := by
  induction elems with
  | nil => exact ⟨1, one_smul G a⟩
  | cons h t ih =>
    simp only [κList, List.foldr_cons] at ih ⊢
    rcases min_choice (h • a) (t.foldr (fun g acc => min (g • a) acc) a) with e | e <;>
      rw [e]
    · exact ⟨h, rfl⟩
    · exact ih

/-- **Correctness of the computable canonical form**: folding over a list
that contains every group element computes `κ`. -/
theorem κList_eq_κ (elems : List G) (helems : ∀ g : G, g ∈ elems) (a : X) :
    κList elems a = κ G a := by
  apply le_antisymm
  · obtain ⟨g, hg⟩ := exists_smul_eq_κ (G := G) a
    rw [← hg]
    exact κList_le elems a (helems g)
  · obtain ⟨g, hg⟩ := exists_smul_eq_κList elems a
    rw [← hg]
    exact κ_le a g

end ColumnarGSets.Framework
