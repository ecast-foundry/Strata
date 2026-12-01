module

public import ColumnarGSets.Instances.JAM.Isomorphisms
public meta import ColumnarGSets.Instances.JAM.ChainMarks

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

By computation: among the `2¹² = 4096` subsets of `G`, every one that
contains `1` and is closed under products is a conjugate of some `Uᵢ`
(`subsets_classified`), and no `Uⱼ` is a conjugate of another `Uᵢ`
(`classes_distinct`). The check quantifies over the type `Finset G` (whose
enumeration is the power set, computed once); quantifying over
`S ∈ univ.powerset` instead recomputes the power set for every candidate
and does not finish in reasonable time. A finite subset closed under products is a subgroup,
and conversely the elements of a subgroup form such a subset.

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

/-- The conjugate `g S g⁻¹` of a finite subset. -/
def conjFinset {G : Type*} [Group G] [DecidableEq G] (g : G) (S : Finset G) : Finset G :=
  S.image fun x => g * x * g⁻¹

/-! ## The computation -/

/-- The representative `U_{i+1}` as a finite subset of the group of BBU. -/
def subgroupOfB (i : Fin 10) : Finset (Gs (Fin 2) .buckled) := subgroupOf i

/-- Every subset of `G` containing `1` and closed under products is a
conjugate of one of the ten representatives. -/
theorem subsets_classified : ∀ S : Finset (Gs (Fin 2) .buckled),
    ((1 : Gs (Fin 2) .buckled) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
      ∃ i : Fin 10, ∃ g : Gs (Fin 2) .buckled,
        S = conjFinset g (subgroupOfB i) := by
  native_decide

/-- No representative is conjugate to another one. -/
theorem classes_distinct : ∀ i j : Fin 10, ∀ g : Gs (Fin 2) .buckled,
    subgroupOfB j = conjFinset g (subgroupOfB i) → i = j := by
  native_decide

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
  obtain ⟨i, g, hSi⟩ := subsets_classified S
    ⟨by simp [S, H.one_mem], fun a ha b hb => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact H.mul_mem ha hb⟩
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
