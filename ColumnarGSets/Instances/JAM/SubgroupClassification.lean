module

public import ColumnarGSets.Instances.JAM.Isomorphisms
public import ColumnarGSets.Instances.JAM.ChainMarks
public import ColumnarGSets.Burnside.CayleyGZ2

/-!
# The subgroups of `G = S₃ × ℤ/2`, classified

Every subgroup of `G` is conjugate to **exactly one** of the ten
representatives `U₁, …, U₁₀` of the paper's `tab:subgroups`
(`subgroup_classification`, `classification_unique`). This completes the
paper's `lem:subgroups` (the ten classes were listed; that the list is
complete and irredundant is proved here), and lets Lemma 4.5 be applied
with the ten representatives only (`exists_equiv_of_tables`).

## Proof

The classification is stated for the group of the BBU spec,
`Gs (Fin 2) .buckled`; every JAM spec has the same group `S₃ × ℤ/2`.

By generation (`Framework/SubgroupLattice.lean`): the conjugates of the ten
representatives (16 subgroups) contain `{1}` and are closed under adjoining
one element, so every subgroup, built from `{1}` one element at a time, is
among them (`Burnside.exists_conj_subgroupOf`). The kernel checks this on
the Cayley model of `G` (`Burnside/CayleyGZ2.lean`): 16 · 12 generations on
bit masks, instead of the `2¹² = 4096` subsets of `G`. No `Uⱼ` is a
conjugate of another `Uᵢ` (`classes_distinct`, 1200 comparisons).

## Main results

- `subgroup_classification`, `classification_unique`.
- **`exists_equiv_of_tables`**: two finite `G`-sets with the same marks on
  `U₁, …, U₁₀` are isomorphic.
- **`BBU_equiv_opt7`**: BBU and option 7 (Janus 1H) are isomorphic `G`-sets
  for every `n`, although their alphabets differ (two and three species):
  together with `opt7_equiv_opt8`, BBU, 7 and 8 are one configuration space.

## References

- Paper §5.1, `lem:subgroups`, `tab:subgroups`; Lemma 4.5.
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets ColumnarGSets.Burnside

export ColumnarGSets.Framework.SubgroupLattice (conjFinset)

/-- The representative `U_{i+1}` as a finite subset of the group of BBU. -/
def subgroupOfB (i : Fin 10) : Finset (Gs (Fin 2) .buckled) := subgroupOf i

/-- No representative is conjugate to another one. -/
theorem classes_distinct : ∀ i j : Fin 10, ∀ g : Gs (Fin 2) .buckled,
    subgroupOfB j = conjFinset g (subgroupOfB i) → i = j := by
  decide +kernel

/-! ## Every subgroup is conjugate to exactly one `Uᵢ` -/

lemma mem_map_conj_Usub {i : Fin 10} {g h : Gs (Fin 2) .buckled} :
    h ∈ (Usub (Fin 2) .buckled i).map (MulAut.conj g).toMonoidHom ↔
      h ∈ conjFinset g (subgroupOfB i) := by
  rw [Subgroup.mem_map]
  simp only [conjFinset, Finset.mem_image]
  rfl

/-- **Every subgroup of `G` is conjugate to one of `U₁, …, U₁₀`.** -/
theorem subgroup_classification (H : Subgroup (Gs (Fin 2) .buckled)) :
    ∃ i g, H = (Usub (Fin 2) .buckled i).map (MulAut.conj g).toMonoidHom := by
  classical
  set S := Finset.univ.filter (· ∈ H) with hS
  -- `Gs (Fin 2) .buckled` is `GZ2`.
  obtain ⟨i, g, hSi⟩ : ∃ i, ∃ g : Gs (Fin 2) .buckled, S = conjFinset g (subgroupOfB i) :=
    Burnside.exists_conj_subgroupOf H
  refine ⟨i, g, ?_⟩
  ext h
  rw [mem_map_conj_Usub, ← hSi]
  simp [S]

/-- **The ten classes are distinct**: if `Uⱼ` is a conjugate of `Uᵢ`, then
`i = j`. -/
theorem classification_unique {i j : Fin 10} {g : Gs (Fin 2) .buckled}
    (h : (Usub (Fin 2) .buckled i).map (MulAut.conj g).toMonoidHom = Usub (Fin 2) .buckled j) : i = j := by
  apply classes_distinct i j g
  ext x
  rw [← mem_map_conj_Usub, h]
  rfl

/-- **Lemma 4.5 with the ten representatives**: two finite `G`-sets with the
same marks on `U₁, …, U₁₀` are isomorphic. -/
theorem exists_equiv_of_tables (X Y : Type) [MulAction (Gs (Fin 2) .buckled) X]
    [MulAction (Gs (Fin 2) .buckled) Y] [Finite X] [Finite Y]
    (h : ∀ i, mark (Usub (Fin 2) .buckled i) X = mark (Usub (Fin 2) .buckled i) Y) :
    ∃ e : X ≃ Y, IsEquivariant (G := Gs (Fin 2) .buckled) e :=
  exists_equiv_of_marks_reps (Usub (Fin 2) .buckled) subgroup_classification X Y h

/-! ## BBU ≅ option 7 -/

/-- Option 7 chains as a `G`-set over the group of BBU (the same
`S₃ × ℤ/2`). -/
instance (n : ℕ) : MulAction (Gs (Fin 2) .buckled) (opt7Rows.chains n) :=
  inferInstanceAs (MulAction (Gs (Fin 3) .buckled) _)

/-- **BBU and option 7 (Janus 1H) are isomorphic `G`-sets for every `n`**,
although their alphabets differ (two and three species). With
`opt7_equiv_opt8`, BBU, 7 and 8 are one configuration space. -/
theorem BBU_equiv_opt7 (n : ℕ) :
    ∃ e : bbuRows.chains n ≃ opt7Rows.chains n, IsEquivariant (G := Gs (Fin 2) .buckled) e :=
  exists_equiv_of_tables _ _ fun i =>
    (marks_BBU i n).trans (marks_opt7 i n).symm

end ColumnarGSets.Instances.JAM
