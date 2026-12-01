module

public import ColumnarGSets.Instances.Square.Options
public import ColumnarGSets.Instances.JAM.SubgroupClassification
public import ColumnarGSets.Alphabets.OrbitTypes
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public meta import ColumnarGSets.Instances.Square.Options
public meta import ColumnarGSets.Instances.JAM.SubgroupClassification

/-!
# The subgroups of `D₄ × ℤ/2` and their table of marks

The symmetry group of the square cell, `G = D₄ × ℤ/2` (order 16), has
**35 subgroups in 27 conjugacy classes**. Representatives `V₀, …, V₂₆` are
listed below (ordered by size), and it is proved by computation that the
list is complete and irredundant: every subgroup is conjugate to exactly
one `Vᵢ`. Their **table of marks** (27 × 27, `M(G/Vᵢ, Vⱼ)`) is computed from
the model orbits `G/Vᵢ` (subsets of `G` under left translation); it is
lower triangular with positive diagonal. With these, Lemma 4.5 and the
orbit-type decomposition apply to the square cell as they do to JAM.

## Main results

- `card_subgroups_sq`: 35 subgroups.
- `sq_subgroup_classification`, `sq_classification_unique`.
- `sqRep_one`, `sqRep_mul`, `sqRep_inv`: the representatives are subgroups.
- `exists_equiv_of_tables_sq`: Lemma 4.5 with the 27 representatives.
- `sqModelMark_eq`: the table of marks; `sqMarkTable_triangular`.
- `stabilizer_sqModel`, `mark_sqModel`: the link with marks of `G`-sets.

## References

- Paper §5.1–5.2 (`lem:subgroups`, `tab:marks` for JAM); the square cell is
  the paper's `subsec:further-instances`, worked out here.
-/

@[expose] public section

namespace ColumnarGSets.Instances.Square

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets ColumnarGSets.Instances.JAM
  MulAction
open Pointwise

/-- The group `G = D₄ × ℤ/2` of the square cell (as the group of the buckled
square spec). -/
abbrev GS : Type := (sqBuckled Unit).G

/-- Shortcut instances: going through `ColumnarSpec.P`/`K` every time makes
the synthesized `Decidable` terms too large for the default `maxSize`. -/
instance : DecidableEq GS := inferInstanceAs (DecidableEq (DihedralGroup 4 × Multiplicative (ZMod 2)))
instance : Fintype GS := inferInstanceAs (Fintype (DihedralGroup 4 × Multiplicative (ZMod 2)))

/-! ## Representatives of the 27 classes -/

/-- The 27 representatives as a list. The data are stored as a `List`, not
with `![…]`: in the interpreter that `native_decide` uses, indexing a
27-entry `![…]` costs about 20 s per access. -/
def sqRepList : List (Finset GS) := [
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (0 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (0 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 3, Multiplicative.ofAdd (0 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 1, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 3, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (0 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (0 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 1, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 3, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 3, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 3, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (0 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 3, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 1, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 3, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (1 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 1, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 3, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (0 : ZMod 2))},
  {(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 1, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 2, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.r 3, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.r 3, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 0, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 1, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 2, Multiplicative.ofAdd (1 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (0 : ZMod 2)), (DihedralGroup.sr 3, Multiplicative.ofAdd (1 : ZMod 2))}]

/-- The representative `Vᵢ` of the `i`-th conjugacy class of subgroups. -/
def sqRep (i : Fin 27) : Finset GS := sqRepList.getD i ∅

/-! ## Classification -/

/-- `D₄ × ℤ/2` has 35 subgroups (subsets containing `1` and closed under
products). -/
theorem card_subgroups_sq :
    (Finset.univ.filter fun S : Finset GS => (1 : GS) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S).card =
      35 := by
  native_decide

/-- Every subgroup is a conjugate of a representative. -/
theorem sq_subsets_classified : ∀ S : Finset GS, ((1 : GS) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
    ∃ i : Fin 27, ∃ g : GS, S = conjFinset g (sqRep i) := by
  native_decide

/-- No representative is conjugate to another one. -/
theorem sq_classes_distinct : ∀ i j : Fin 27, ∀ g : GS, sqRep j = conjFinset g (sqRep i) → i = j := by
  native_decide

theorem sqRep_one : ∀ i : Fin 27, (1 : GS) ∈ sqRep i := by native_decide

theorem sqRep_mul : ∀ i : Fin 27, ∀ a ∈ sqRep i, ∀ b ∈ sqRep i, a * b ∈ sqRep i := by
  native_decide

theorem sqRep_inv : ∀ i : Fin 27, ∀ a ∈ sqRep i, a⁻¹ ∈ sqRep i := by native_decide

/-- The representative `Vᵢ` as a subgroup. -/
def SqU (i : Fin 27) : Subgroup GS :=
  finsetSubgroup (sqRep i) (sqRep_one i) (sqRep_mul i) (sqRep_inv i)

lemma mem_map_conj_SqU {i : Fin 27} {g h : GS} :
    h ∈ (SqU i).map (MulAut.conj g).toMonoidHom ↔ h ∈ conjFinset g (sqRep i) := by
  rw [Subgroup.mem_map]
  simp only [conjFinset, Finset.mem_image]
  rfl

/-- **Every subgroup of `D₄ × ℤ/2` is conjugate to one of `V₀, …, V₂₆`.** -/
theorem sq_subgroup_classification (H : Subgroup GS) :
    ∃ i g, H = (SqU i).map (MulAut.conj g).toMonoidHom := by
  classical
  set S := Finset.univ.filter (· ∈ H)
  obtain ⟨i, g, hSi⟩ := sq_subsets_classified S
    ⟨by simp [S, H.one_mem], fun a ha b hb => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact H.mul_mem ha hb⟩
  refine ⟨i, g, ?_⟩
  ext h
  rw [mem_map_conj_SqU, ← hSi]
  simp [S]

/-- **The 27 classes are distinct.** -/
theorem sq_classification_unique {i j : Fin 27} {g : GS}
    (h : (SqU i).map (MulAut.conj g).toMonoidHom = SqU j) : i = j := by
  apply sq_classes_distinct i j g
  ext x
  rw [← mem_map_conj_SqU, h]
  rfl

/-- **Lemma 4.5 for the square cell**: two finite `G`-sets with the same
marks on `V₀, …, V₂₆` are isomorphic. -/
theorem exists_equiv_of_tables_sq (X Y : Type) [MulAction GS X] [MulAction GS Y] [Finite X]
    [Finite Y] (h : ∀ i, mark (SqU i) X = mark (SqU i) Y) :
    ∃ e : X ≃ Y, IsEquivariant (G := GS) e :=
  exists_equiv_of_marks_reps SqU sq_subgroup_classification X Y h

/-! ## The table of marks -/

/-- The rows of the table of marks, as a list (see `sqRepList`). -/
def sqMarkTableList : List (List ℕ) :=
  [[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [8, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 4, 4, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 4, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 4, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 4, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0],
    [2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    [2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    [2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
    [2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The table of marks of `D₄ × ℤ/2`: row `i` is the transitive `G`-set
`G/Vᵢ`, column `j` the subgroup `Vⱼ`. -/
def sqMarkTable (i j : Fin 27) : ℕ := (sqMarkTableList.getD i []).getD j 0

/-- The mark of `Vⱼ` on the orbit of `Vᵢ` under left translation, by
computation. -/
def sqModelMark (i j : Fin 27) : ℕ :=
  (((Finset.univ : Finset GS).image (· • sqRep i)).filter
    fun C => ∀ h ∈ sqRep j, h • C = C).card

/-- **The table of marks of `D₄ × ℤ/2`.** -/
theorem sqModelMark_eq : ∀ i j, sqModelMark i j = sqMarkTable i j := by native_decide

/-- The table is lower triangular (classes ordered by size). -/
theorem sqMarkTable_triangular : ∀ i j : Fin 27, i < j → sqMarkTable i j = 0 := by native_decide

theorem stab_sqModel : ∀ i : Fin 27, ∀ g : GS, g • sqRep i = sqRep i ↔ g ∈ sqRep i := by
  native_decide

/-- The subset `Vᵢ` of `G` has stabilizer `Vᵢ` under left translation: its
orbit is a copy of `G/Vᵢ`. -/
lemma stabilizer_sqModel (i : Fin 27) : stabilizer GS (sqRep i) = SqU i := by
  ext g
  rw [mem_stabilizer_iff]
  exact stab_sqModel i g

/-- The model marks are the marks of the `G`-sets `G/Vᵢ`. -/
lemma mark_sqModel (i j : Fin 27) :
    mark (SqU j) (orbitSub (G := GS) (sqRep i)) = sqMarkTable i j := by
  rw [← sqModelMark_eq, sqModelMark, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun y => ⟨y.1.1, Finset.mem_filter.2 ⟨by
          obtain ⟨g, hg⟩ := y.1.2
          exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, hg⟩,
        fun h hh => congrArg Subtype.val (y.2 h hh)⟩⟩
      invFun := fun C => ⟨⟨C.1, by
          obtain ⟨g, -, hg⟩ := Finset.mem_image.1 (Finset.mem_filter.1 C.2).1
          exact ⟨g, hg⟩⟩,
        fun h hh => Subtype.ext ((Finset.mem_filter.1 C.2).2 h hh)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end ColumnarGSets.Instances.Square
