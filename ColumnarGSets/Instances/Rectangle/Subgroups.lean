module

public import ColumnarGSets.Instances.Rectangle.Spec
public import ColumnarGSets.Instances.JAM.SubgroupClassification
public import ColumnarGSets.Alphabets.OrbitTypes
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# The subgroups of `D₂ × ℤ/2` and their table of marks

The symmetry group of the rectangular cell, `G = D₂ × ℤ/2` (order 8), is
**abelian**: every element is its own inverse, so `G ≅ (ℤ/2)³`. Hence every
subgroup is normal and **each conjugacy class has a single subgroup**:
there are **16 subgroups in 16 classes** (the trivial one, 7 of order 2,
7 of order 4, and `G`). Representatives `W₀, …, W₁₅` are listed by size,
and it is proved by computation that the list is complete and
irredundant.

The **table of marks** (16 × 16, `M(G/Wᵢ, Wⱼ)`) is lower triangular with
positive diagonal and, as for every abelian group, has a closed form:
`M(G/Wᵢ, Wⱼ) = |G/Wᵢ| = 8 / |Wᵢ|` if `Wⱼ ≤ Wᵢ`, and `0` otherwise
(`rectMarkTable_eq_ite`). With it, Lemma 4.5 applies to the rectangular
cell as it does to JAM and to the square.

## Main results

- `card_subgroups_rect`: 16 subgroups.
- `rect_conj_trivial`: conjugation fixes every representative (all
  subgroups are normal).
- `rect_subgroup_classification`, `rect_classification_unique`.
- `rectRep_one`, `rectRep_mul`, `rectRep_inv`: the representatives are
  subgroups.
- `exists_equiv_of_tables_rect`: Lemma 4.5 with the 16 representatives.
- `rectModelMark_eq`: the table of marks; `rectMarkTable_triangular`;
  **`rectMarkTable_eq_ite`**: the abelian closed form.
- `stabilizer_rectModel`, `mark_rectModel`: the link with marks of `G`-sets.

## Notes

The data are stored as `List`s, not `![…]` (slow in the interpreter that
`native_decide` uses), and `GR` has shortcut `DecidableEq`/`Fintype`
instances; see the ROADMAP gotchas. The whole module checks in seconds.

## References

- Paper §5.1–5.2; `Instances/Square/Subgroups.lean` (`D₄ × ℤ/2`),
  `Instances/JAM/SubgroupClassification.lean` (`S₃ × ℤ/2`).
-/

@[expose] public section

namespace ColumnarGSets.Instances.Rectangle

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets ColumnarGSets.Instances.JAM
  ColumnarGSets.Framework.SubgroupLattice CayleyModel
  MulAction
open Pointwise

/-- The group `G = D₂ × ℤ/2` of the rectangular cell (as the group of the
buckled rectangular spec). -/
abbrev GR : Type := (rectBuckled Unit).G

/-- Shortcut instances (see `Square/Subgroups.lean`). -/
instance : DecidableEq GR := inferInstanceAs (DecidableEq (D2 × Multiplicative (ZMod 2)))
instance : Fintype GR := inferInstanceAs (Fintype (D2 × Multiplicative (ZMod 2)))

/-! ## Representatives of the 16 classes -/

/-- The 16 subgroups, ordered by size. -/
def rectRepList : List (Finset GR) := [
  {(eR0, 1)},
  {(eR0, 1), (eR0, Z2.v)},
  {(eR0, 1), (eR2, 1)},
  {(eR0, 1), (eR2, Z2.v)},
  {(eR0, 1), (eSR1, 1)},
  {(eR0, 1), (eSR1, Z2.v)},
  {(eR0, 1), (eSR3, 1)},
  {(eR0, 1), (eSR3, Z2.v)},
  {(eR0, 1), (eR0, Z2.v), (eR2, 1), (eR2, Z2.v)},
  {(eR0, 1), (eR0, Z2.v), (eSR1, 1), (eSR1, Z2.v)},
  {(eR0, 1), (eR2, 1), (eSR1, 1), (eSR3, 1)},
  {(eR0, 1), (eR2, Z2.v), (eSR1, Z2.v), (eSR3, 1)},
  {(eR0, 1), (eR2, Z2.v), (eSR1, 1), (eSR3, Z2.v)},
  {(eR0, 1), (eR2, 1), (eSR1, Z2.v), (eSR3, Z2.v)},
  {(eR0, 1), (eR0, Z2.v), (eSR3, 1), (eSR3, Z2.v)},
  {(eR0, 1), (eR0, Z2.v), (eR2, 1), (eR2, Z2.v), (eSR1, 1), (eSR1, Z2.v), (eSR3, 1), (eSR3, Z2.v)}]

/-- The representative `Wᵢ` of the `i`-th (conjugacy) class of subgroups. -/
def rectRep (i : Fin 16) : Finset GR := rectRepList.getD i ∅

/-! ## The Cayley model

The elements numbered `0, …, 7`: `e, v, r², r²v, sr, srv, sr³, sr³v`
(`Framework/SubgroupLattice.lean`). The table was computed once by
evaluation; `rect_mul_spec` checks it. -/

/-- The elements of `GR` in the order of the model. -/
def rectEltList : List GR :=
  [(eR0, 1), (eR0, Z2.v), (eR2, 1), (eR2, Z2.v), (eSR1, 1), (eSR1, Z2.v), (eSR3, 1), (eSR3, Z2.v)]

/-- The element number `a` (and `1` past the end). -/
def rectElt (a : ℕ) : GR := rectEltList.getD a 1

/-- The multiplication table (entry `8a + b`, 3 bits). -/
def rectTable : ℕ := 128103731026666216992906866963913124190149483821082003080

/-- The inverses (entry `a`, 3 bits). -/
def rectInvTable : ℕ := 16434824

theorem rect_mul_spec : ∀ a < 8, ∀ b < 8,
    tableMul 8 3 rectTable a b < 8 ∧ rectElt (tableMul 8 3 rectTable a b) = rectElt a * rectElt b := by
  decide +kernel

theorem rect_inv_spec : ∀ a < 8,
    (rectInvTable >>> (3 * a)) % 2 ^ 3 < 8 ∧
      rectElt ((rectInvTable >>> (3 * a)) % 2 ^ 3) = (rectElt a)⁻¹ := by
  decide +kernel

theorem rect_surj : ∀ g : GR, ∃ a < 8, rectElt a = g := by decide +kernel

theorem rect_inj : ∀ a < 8, ∀ b < 8, rectElt a = rectElt b → a = b := by decide +kernel

/-- **The Cayley model of `D₂ × ℤ/2`.** -/
def rectModel : CayleyModel GR where
  n := 8
  elt := rectElt
  mul := tableMul 8 3 rectTable
  inv a := (rectInvTable >>> (3 * a)) % 2 ^ 3
  zero_lt := by decide
  elt_zero := rfl
  mul_lt a ha b hb := (rect_mul_spec a ha b hb).1
  elt_mul a ha b hb := (rect_mul_spec a ha b hb).2
  inv_lt a ha := (rect_inv_spec a ha).1
  elt_inv a ha := (rect_inv_spec a ha).2
  surj := rect_surj
  inj := rect_inj

/-- The masks of the 16 representatives. -/
def rectMaskList : List ℕ := [1, 3, 5, 9, 17, 33, 65, 129, 15, 51, 85, 105, 153, 165, 195, 255]

/-- The mask of `Wᵢ`. -/
def rectMask (i : Fin 16) : ℕ := rectMaskList.getD i 0

theorem decode_rectMask : ∀ i, rectModel.decode (rectMask i) = rectRep i := by decide +kernel

theorem rectMask_isSubgroup : ∀ i, rectModel.IsSubgroupMask (rectMask i) := by decide +kernel

/-! ## Classification

By generation (`Framework/SubgroupLattice.lean`), on the Cayley model:
the 16 representatives (each its own conjugacy class) contain `{1}` and are
closed under adjoining one element. -/

theorem rect_one_mem_conjClosure : 1 ∈ rectModel.conjClosure (List.ofFn rectMask) := by
  decide +kernel

theorem rect_genClosed : ∀ m ∈ rectModel.conjClosure (List.ofFn rectMask), ∀ g < rectModel.n,
    m.testBit g = false → rectModel.gen 2 m g ∈ rectModel.conjClosure (List.ofFn rectMask) := by
  decide +kernel

/-- `D₂ × ℤ/2` has 16 subgroups (subsets containing `1` and closed under
products). -/
theorem card_subgroups_rect :
    (Finset.univ.filter fun S : Finset GR => (1 : GR) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S).card =
      16 := by
  rw [rectModel.card_closed_eq _ 2 rect_one_mem_conjClosure rect_genClosed
    (fun r hr => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr; exact rectMask_isSubgroup i)]
  decide +kernel

/-- `G` is abelian, so conjugation fixes every subgroup. -/
theorem rect_conj_trivial (i : Fin 16) (g : GR) : conjFinset g (rectRep i) = rectRep i := by
  have h : ∀ i, ∀ h < 8, rectModel.conj h (rectMask i) = rectMask i := by decide +kernel
  obtain ⟨a, ha, rfl⟩ := rectModel.surj g
  rw [← decode_rectMask, ← rectModel.decode_conj ha, h i a ha]

/-- Every subgroup is a conjugate of a representative. -/
theorem rect_subsets_classified : ∀ S : Finset GR, ((1 : GR) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
    ∃ i : Fin 16, ∃ g : GR, S = conjFinset g (rectRep i) := by
  rintro S ⟨hS1, hSmul⟩
  obtain ⟨r, hr, g, hg⟩ :=
    rectModel.exists_conj_of_genClosed _ 2 rect_one_mem_conjClosure rect_genClosed S hS1 hSmul
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
  exact ⟨i, g, by rw [hg, decode_rectMask]⟩

/-- No representative is conjugate to another one. -/
theorem rect_classes_distinct (i j : Fin 16) (g : GR) (h : rectRep j = conjFinset g (rectRep i)) :
    i = j :=
  rectModel.eq_of_conj_eq rectMask (by decide +kernel) (by rwa [decode_rectMask, decode_rectMask])

theorem rectRep_one (i : Fin 16) : (1 : GR) ∈ rectRep i := by
  rw [← decode_rectMask]; exact (rectMask_isSubgroup i).one_mem

theorem rectRep_mul (i : Fin 16) : ∀ a ∈ rectRep i, ∀ b ∈ rectRep i, a * b ∈ rectRep i := by
  rw [← decode_rectMask]; exact (rectMask_isSubgroup i).mul_mem

theorem rectRep_inv (i : Fin 16) : ∀ a ∈ rectRep i, a⁻¹ ∈ rectRep i := by
  rw [← decode_rectMask]; exact (rectMask_isSubgroup i).inv_mem

/-- The representative `Wᵢ` as a subgroup. -/
def RectU (i : Fin 16) : Subgroup GR :=
  finsetSubgroup (rectRep i) (rectRep_one i) (rectRep_mul i) (rectRep_inv i)

lemma mem_map_conj_RectU {i : Fin 16} {g h : GR} :
    h ∈ (RectU i).map (MulAut.conj g).toMonoidHom ↔ h ∈ conjFinset g (rectRep i) := by
  rw [Subgroup.mem_map]
  simp only [conjFinset, Finset.mem_image]
  rfl

/-- **Every subgroup of `D₂ × ℤ/2` is one of `W₀, …, W₁₅`** (up to
conjugation, which here does nothing). -/
theorem rect_subgroup_classification (H : Subgroup GR) :
    ∃ i g, H = (RectU i).map (MulAut.conj g).toMonoidHom := by
  classical
  set S := Finset.univ.filter (· ∈ H)
  obtain ⟨i, g, hSi⟩ := rect_subsets_classified S
    ⟨by simp [S, H.one_mem], fun a ha b hb => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact H.mul_mem ha hb⟩
  refine ⟨i, g, ?_⟩
  ext h
  rw [mem_map_conj_RectU, ← hSi]
  simp [S]

/-- **The 16 classes are distinct.** -/
theorem rect_classification_unique {i j : Fin 16} {g : GR}
    (h : (RectU i).map (MulAut.conj g).toMonoidHom = RectU j) : i = j := by
  apply rect_classes_distinct i j g
  ext x
  rw [← mem_map_conj_RectU, h]
  rfl

/-- **Lemma 4.5 for the rectangular cell**: two finite `G`-sets with the same
marks on `W₀, …, W₁₅` are isomorphic. -/
theorem exists_equiv_of_tables_rect (X Y : Type) [MulAction GR X] [MulAction GR Y] [Finite X]
    [Finite Y] (h : ∀ i, mark (RectU i) X = mark (RectU i) Y) :
    ∃ e : X ≃ Y, IsEquivariant (G := GR) e :=
  exists_equiv_of_marks_reps RectU rect_subgroup_classification X Y h

/-! ## The table of marks -/

/-- The rows of the table of marks, as a list. -/
def rectMarkTableList : List (List ℕ) :=
  [[8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
   [2, 2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
   [2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0],
   [2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0],
   [2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0],
   [2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0],
   [2, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The table of marks of `D₂ × ℤ/2`: row `i` is the transitive `G`-set
`G/Wᵢ`, column `j` the subgroup `Wⱼ`. -/
def rectMarkTable (i j : Fin 16) : ℕ := (rectMarkTableList.getD i []).getD j 0

/-- The mark of `Wⱼ` on the orbit of `Wᵢ` under left translation, by
computation. -/
def rectModelMark (i j : Fin 16) : ℕ :=
  (((Finset.univ : Finset GR).image (· • rectRep i)).filter
    fun C => ∀ h ∈ rectRep j, h • C = C).card

/-- The table of marks on the Cayley model (`maskMark`). -/
theorem rect_maskMark_eq :
    ∀ i j : Fin 16, rectModel.maskMark (rectMask i) (rectMask j) = rectMarkTable i j := by
  decide +kernel

/-- **The table of marks of `D₂ × ℤ/2`**, counted on the group
(`cosetMark_decode`). -/
theorem rectModelMark_eq (i j : Fin 16) : rectModelMark i j = rectMarkTable i j := by
  have h : rectModelMark i j = cosetMark (rectRep i) (rectRep j) := rfl
  rw [h, ← decode_rectMask, ← decode_rectMask, rectModel.cosetMark_decode (rectMask_isSubgroup i),
    rect_maskMark_eq]

/-- The table is lower triangular (classes ordered by size). -/
theorem rectMarkTable_triangular : ∀ i j : Fin 16, i < j → rectMarkTable i j = 0 := by
  decide +kernel

/-- **The abelian closed form**: `M(G/Wᵢ, Wⱼ) = |G/Wᵢ|` if `Wⱼ ≤ Wᵢ`, else `0`.
(In an abelian group `G/Wᵢ` is a group on which `Wⱼ` acts trivially or
freely.) -/
theorem rectMarkTable_eq_ite : ∀ i j : Fin 16,
    rectMarkTable i j = if rectRep j ⊆ rectRep i then 8 / (rectRep i).card else 0 := by
  decide +kernel

theorem stab_rectModel (i : Fin 16) (g : GR) : g • rectRep i = rectRep i ↔ g ∈ rectRep i :=
  smul_finset_eq_iff (rectRep_one i) (rectRep_mul i)

/-- The subset `Wᵢ` of `G` has stabilizer `Wᵢ` under left translation: its
orbit is a copy of `G/Wᵢ`. -/
lemma stabilizer_rectModel (i : Fin 16) : stabilizer GR (rectRep i) = RectU i := by
  ext g
  rw [mem_stabilizer_iff]
  exact stab_rectModel i g

/-- The model marks are the marks of the `G`-sets `G/Wᵢ`. -/
lemma mark_rectModel (i j : Fin 16) :
    mark (RectU j) (orbitSub (G := GR) (rectRep i)) = rectMarkTable i j := by
  rw [← rectModelMark_eq, rectModelMark, ← Nat.card_eq_finsetCard]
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

end ColumnarGSets.Instances.Rectangle
