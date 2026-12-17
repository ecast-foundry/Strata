module

public import Strata.Instances.Square.Options
public import Strata.Alphabets.SubgroupMarks
public import Strata.Framework.SubgroupLattice
public import Strata.Alphabets.OrbitTypes
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# The subgroups of `D₄ × ℤ/2` and their table of marks

The symmetry group of the square cell, `G = D₄ × ℤ/2` (order 16), has
**35 subgroups in 27 conjugacy classes**. Representatives `V₀, …, V₂₆` are
listed below (ordered by size), and it is proved by computation that the
list is complete and irredundant: every subgroup is conjugate to exactly
one `Vᵢ`. Their **table of marks** (27 × 27, `M(G/Vᵢ, Vⱼ)`) is computed from
the model orbits `G/Vᵢ` (subsets of `G` under left translation); it is
lower triangular with positive diagonal. With these, the Marks Lemma and the
orbit-type decomposition apply to the square cell as they do to JAM.

## Main results

- `card_subgroups_sq`: 35 subgroups.
- `sq_subgroup_classification`, `sq_classification_unique`.
- `sqRep_one`, `sqRep_mul`, `sqRep_inv`: the representatives are subgroups.
- `exists_equiv_of_tables_sq`: the Marks Lemma with the 27 representatives.
- `sqModelMark_eq`: the table of marks; `sqMarkTable_triangular`.
- `stabilizer_sqModel`, `mark_sqModel`: the link with marks of `G`-sets.
- `sq_marks_system`: the Burnside-ring identity for any finite `G`-set.

## References

-/

@[expose] public section

namespace Strata.Instances.Square

open Strata Strata.Framework Strata.Alphabets
  MulAction Strata.Framework.SubgroupLattice CayleyModel
open Pointwise

/-- The group `G = D₄ × ℤ/2` of the square cell (as the group of the buckled
square spec). -/
abbrev GS : Type := (sqBuckled Unit).G

/-- Shortcut instances: going through `ProductSpec.P`/`K` every time makes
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

/-! ## The Cayley model

The elements numbered `0, …, 15`: `rⁱ, rⁱv` for `i = 0, …, 3`, then
`srⁱ, srⁱv` (`Framework/SubgroupLattice.lean`). The table was computed once
by evaluation; `sq_mul_spec` checks it. -/

/-- The elements of `GS` in the order of the model. -/
def sqEltList : List GS :=
  [(DihedralGroup.r 0, Multiplicative.ofAdd (0 : ZMod 2)),
    (DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2)),
    (DihedralGroup.r 1, Multiplicative.ofAdd (0 : ZMod 2)),
    (DihedralGroup.r 1, Multiplicative.ofAdd (1 : ZMod 2)),
    (DihedralGroup.r 2, Multiplicative.ofAdd (0 : ZMod 2)),
    (DihedralGroup.r 2, Multiplicative.ofAdd (1 : ZMod 2)),
    (DihedralGroup.r 3, Multiplicative.ofAdd (0 : ZMod 2)),
    (DihedralGroup.r 3, Multiplicative.ofAdd (1 : ZMod 2)),
    (DihedralGroup.sr 0, Multiplicative.ofAdd (0 : ZMod 2)),
    (DihedralGroup.sr 0, Multiplicative.ofAdd (1 : ZMod 2)),
    (DihedralGroup.sr 1, Multiplicative.ofAdd (0 : ZMod 2)),
    (DihedralGroup.sr 1, Multiplicative.ofAdd (1 : ZMod 2)),
    (DihedralGroup.sr 2, Multiplicative.ofAdd (0 : ZMod 2)),
    (DihedralGroup.sr 2, Multiplicative.ofAdd (1 : ZMod 2)),
    (DihedralGroup.sr 3, Multiplicative.ofAdd (0 : ZMod 2)),
    (DihedralGroup.sr 3, Multiplicative.ofAdd (1 : ZMod 2))]

/-- The element number `a` (and `1` past the end). -/
def sqElt (a : ℕ) : GS := sqEltList.getD a 1

/-- The multiplication table (entry `16a + b`, 4 bits). -/
def sqTable : ℕ :=
  985500109867499851920492705422273960128686332851216450741598079210355514196015995549581573868056465340689485320653824762216771383027443311582511273962299674066855996059684753540620511044646240551761478121953220111039798491186026533501840071189100021956706850709315190951898558181373086378841788796879778320

/-- The inverses (entry `a`, 4 bits). -/
def sqInvTable : ℕ := 18364758543352231440

theorem sq_mul_spec : ∀ a < 16, ∀ b < 16,
    tableMul 16 4 sqTable a b < 16 ∧ sqElt (tableMul 16 4 sqTable a b) = sqElt a * sqElt b := by
  decide +kernel

theorem sq_inv_spec : ∀ a < 16,
    (sqInvTable >>> (4 * a)) % 2 ^ 4 < 16 ∧ sqElt ((sqInvTable >>> (4 * a)) % 2 ^ 4) = (sqElt a)⁻¹ := by
  decide +kernel

theorem sq_surj : ∀ g : GS, ∃ a < 16, sqElt a = g := by decide +kernel

theorem sq_inj : ∀ a < 16, ∀ b < 16, sqElt a = sqElt b → a = b := by decide +kernel

/-- **The Cayley model of `D₄ × ℤ/2`.** -/
def sqModel : CayleyModel GS where
  n := 16
  elt := sqElt
  mul := tableMul 16 4 sqTable
  inv a := (sqInvTable >>> (4 * a)) % 2 ^ 4
  zero_lt := by decide
  elt_zero := rfl
  mul_lt a ha b hb := (sq_mul_spec a ha b hb).1
  elt_mul a ha b hb := (sq_mul_spec a ha b hb).2
  inv_lt a ha := (sq_inv_spec a ha).1
  elt_inv a ha := (sq_inv_spec a ha).2
  surj := sq_surj
  inj := sq_inj

/-- The masks of the 27 representatives. -/
def sqMaskList : List ℕ :=
  [1, 3, 17, 33, 257, 513, 1025, 2049, 51, 771, 3075, 85, 153, 4369, 8721, 17425, 34833, 8481,
    33825, 255, 13107, 52275, 21845, 43605, 39321, 26265, 65535]

/-- The mask of `Vᵢ`. -/
def sqMask (i : Fin 27) : ℕ := sqMaskList.getD i 0

theorem decode_sqMask : ∀ i, sqModel.decode (sqMask i) = sqRep i := by decide +kernel

theorem sqMask_isSubgroup : ∀ i, sqModel.IsSubgroupMask (sqMask i) := by decide +kernel

/-! ## Classification

By generation (`Framework/SubgroupLattice.lean`): the conjugates of the 27
representatives (35 subgroups) contain `{1}` and are closed under adjoining
one element, checked on the Cayley model (35 · 16 generations on bit masks,
instead of the `2¹⁶ = 65 536` subsets of `G`). -/

/-- The masks of the 35 subgroups (the conjugates of the representatives),
by size, in four parts: the kernel checks each part separately, which keeps
its memory low. -/
def sqSub₁ : List ℕ := [1, 3, 17, 33, 257, 513, 1025, 2049, 4097, 8193, 16385, 32769]
def sqSub₂ : List ℕ := [51, 85, 153, 771, 3075, 4369, 4641, 8481]
def sqSub₃ : List ℕ := [8721, 12291, 17425, 18465, 33825, 34833, 49155]
def sqSub₄ : List ℕ := [255, 13107, 21845, 26265, 39321, 43605, 52275, 65535]

/-- All 35 subgroup masks. -/
def sqSubMasks : List ℕ := sqSub₁ ++ sqSub₂ ++ sqSub₃ ++ sqSub₄

theorem sq_conjClosure_perm : (sqModel.conjClosure (List.ofFn sqMask)).Perm sqSubMasks := by
  decide +kernel

theorem sq_one_mem_conjClosure : 1 ∈ sqModel.conjClosure (List.ofFn sqMask) :=
  sq_conjClosure_perm.mem_iff.2 (by decide +kernel)

theorem sq_gen₁ : ∀ m ∈ sqSub₁, ∀ g < 16, m.testBit g = false → sqModel.gen 4 m g ∈ sqSubMasks := by
  decide +kernel
theorem sq_gen₂ : ∀ m ∈ sqSub₂, ∀ g < 16, m.testBit g = false → sqModel.gen 4 m g ∈ sqSubMasks := by
  decide +kernel
theorem sq_gen₃ : ∀ m ∈ sqSub₃, ∀ g < 16, m.testBit g = false → sqModel.gen 4 m g ∈ sqSubMasks := by
  decide +kernel
theorem sq_gen₄ : ∀ m ∈ sqSub₄, ∀ g < 16, m.testBit g = false → sqModel.gen 4 m g ∈ sqSubMasks := by
  decide +kernel

theorem sq_genClosed : ∀ m ∈ sqModel.conjClosure (List.ofFn sqMask), ∀ g < sqModel.n,
    m.testBit g = false → sqModel.gen 4 m g ∈ sqModel.conjClosure (List.ofFn sqMask) := by
  simp only [sq_conjClosure_perm.mem_iff]
  intro m hm
  simp only [sqSubMasks, List.mem_append] at hm
  rcases hm with ((hm | hm) | hm) | hm
  exacts [sq_gen₁ m hm, sq_gen₂ m hm, sq_gen₃ m hm, sq_gen₄ m hm]

/-- `D₄ × ℤ/2` has 35 subgroups (subsets containing `1` and closed under
products). -/
theorem card_subgroups_sq :
    (Finset.univ.filter fun S : Finset GS => (1 : GS) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S).card =
      35 := by
  rw [sqModel.card_closed_eq _ 4 sq_one_mem_conjClosure sq_genClosed
    (fun r hr => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr; exact sqMask_isSubgroup i),
    sq_conjClosure_perm.length_eq]
  rfl

/-- Every subgroup is a conjugate of a representative. -/
theorem sq_subsets_classified : ∀ S : Finset GS, ((1 : GS) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
    ∃ i : Fin 27, ∃ g : GS, S = conjFinset g (sqRep i) := by
  rintro S ⟨hS1, hSmul⟩
  obtain ⟨r, hr, g, hg⟩ :=
    sqModel.exists_conj_of_genClosed _ 4 sq_one_mem_conjClosure sq_genClosed S hS1 hSmul
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
  exact ⟨i, g, by rw [hg, decode_sqMask]⟩

/-- No representative is conjugate to another one. -/
theorem sq_classes_distinct (i j : Fin 27) (g : GS) (h : sqRep j = conjFinset g (sqRep i)) :
    i = j :=
  sqModel.eq_of_conj_eq sqMask (by decide +kernel) (by rwa [decode_sqMask, decode_sqMask])

theorem sqRep_one (i : Fin 27) : (1 : GS) ∈ sqRep i := by
  rw [← decode_sqMask]; exact (sqMask_isSubgroup i).one_mem

theorem sqRep_mul (i : Fin 27) : ∀ a ∈ sqRep i, ∀ b ∈ sqRep i, a * b ∈ sqRep i := by
  rw [← decode_sqMask]; exact (sqMask_isSubgroup i).mul_mem

theorem sqRep_inv (i : Fin 27) : ∀ a ∈ sqRep i, a⁻¹ ∈ sqRep i := by
  rw [← decode_sqMask]; exact (sqMask_isSubgroup i).inv_mem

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

/-- **The Marks Lemma for the square cell**: two finite `G`-sets with the same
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

/-- The table of marks on the Cayley model: `#{x : x⁻¹ Vⱼ x ⊆ Vᵢ} / |Vᵢ|`,
on bit masks (`maskMark`). -/
theorem sq_maskMark_eq : ∀ i j : Fin 27, sqModel.maskMark (sqMask i) (sqMask j) = sqMarkTable i j := by
  decide +kernel

/-- **The table of marks of `D₄ × ℤ/2`**, counted on the group
(`cosetMark_decode`). -/
theorem sqModelMark_eq (i j : Fin 27) : sqModelMark i j = sqMarkTable i j := by
  have h : sqModelMark i j = cosetMark (sqRep i) (sqRep j) := rfl
  rw [h, ← decode_sqMask, ← decode_sqMask, sqModel.cosetMark_decode (sqMask_isSubgroup i),
    sq_maskMark_eq]

/-- The table is lower triangular (classes ordered by size). -/
theorem sqMarkTable_triangular : ∀ i j : Fin 27, i < j → sqMarkTable i j = 0 := by decide +kernel

theorem stab_sqModel (i : Fin 27) (g : GS) : g • sqRep i = sqRep i ↔ g ∈ sqRep i :=
  smul_finset_eq_iff (sqRep_one i) (sqRep_mul i)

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

/-! ## The Burnside-ring identity -/

/-- The number of orbits of `X` of type `Vᵢ`. -/
noncomputable abbrev sqMult (X : Type) [MulAction GS X] (i : Fin 27) : ℕ :=
  classMult X SqU sq_subgroup_classification i

/-- **The Burnside-ring identity**: `β_X(Vⱼ) = Σᵢ aᵢ(X) · M(G/Vᵢ, Vⱼ)`. -/
theorem sq_marks_system (X : Type) [MulAction GS X] [Finite X] (j : Fin 27) :
    mark (SqU j) X = ∑ i, sqMult X i * sqMarkTable i j :=
  marks_system_of_table X sqRep stabilizer_sqModel sqMarkTable mark_sqModel j

end Strata.Instances.Square
