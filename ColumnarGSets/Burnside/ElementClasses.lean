module

public import ColumnarGSets.Instances.JAM.Instances
public import ColumnarGSets.GroupAction
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# ElementClasses: the 6 conjugacy classes of elements of `G = S₃ × ℤ/2`

This module formalizes the paper's Lemma 5.2 (`lem:subgroups`): the
12-element group `G = S₃ × ℤ/2` has exactly 6 conjugacy classes, with
sizes 1, 1, 3, 3, 2, 2 (summing to 12).

## Main definitions

- `GZ2 := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)`: the abstract
  group `G` (using `ZMod 2`, not `Bool`, for compatibility with the
  paper's notation and with the `Multiplicative` machinery).
- `pId, pSwap01, pSwap02, pSwap12, pCyc, pCycInv`: the 6 permutations of
  `Fin 3` used as representatives.
- `repE, repV, repTau, repTauV, repOmega, repOmegaV`: the 6 conjugacy
  class representatives.
- `classE, classV, classTau, classTauV, classOmega, classOmegaV`: the 6
  conjugacy classes, as explicit `Finset GZ2` literals.

## Main results

- `card_classE = 1`, `card_classV = 1`: sizes of the classes `{e}` and
  `{v}`.
- `card_classTau = 3`, `card_classTauV = 3`: sizes of the transposition
  classes.
- `card_classOmega = 2`, `card_classOmegaV = 2`: sizes of the 3-cycle
  classes.
- `sum_card_classes = 12`: the class sizes sum to `|G| = 12`.
- `union_classes_eq_univ`: the 6 classes cover `G`.
- `classes_disjoint`: the 6 classes are pairwise disjoint.

## Implementation notes

**The 6 classes are written as explicit `Finset` literals**, not computed
via `Finset.univ.image (fun h => h * g * h⁻¹)`. The reason is
computability: `Finset.univ.image` is `noncomputable`, which would block
`native_decide` on the class sizes. See ADR-0009 for the full rationale.

**The cardinalities and structural properties are verified with
`native_decide`**, which requires the full build (`lake build
ColumnarGSets columnar_gsets_main`, see ADR-0005).

**The distinction between `GZ2` and `JAMP × JAMK`**: `GZ2` uses
`Multiplicative (ZMod 2)` because the paper's notation is cleaner with
`ℤ/2`, and because the `MulAction` of `ZMod 2` on `Fin 3` is not needed
here (we only need the group structure, not the action). The computational
side (`Burnside/Marks.lean`, `Burnside/Enumeration.lean`) uses
`JAMP × JAMK` with `JAMK = Bool`, because that is what `native_decide` can
handle (see ADR-0001).

**The classes are:**
- `classE = {e}` (the identity).
- `classV = {v}` (the involution, no column permutation).
- `classTau = {(0 1), (0 2), (1 2)}` (the 3 transpositions, no `v`).
- `classTauV = {(0 1)v, (0 2)v, (1 2)v}` (the 3 transpositions with `v`).
- `classOmega = {ω, ω²}` (the 2 three-cycles, no `v`).
- `classOmegaV = {ωv, ω²v}` (the 2 three-cycles with `v`).

## References

- Paper §5, Lemma 5.2 (`lem:subgroups`: classification of conjugacy
  classes).
- Paper §5, Table 2 (the 6 classes with sizes and orders).
- [ADR-0001](../../../docs/adr/0001-use-bool-for-jamk.md): the
  `JAMK = Bool` decision, which is *not* used in this file.
- [ADR-0009](../../../docs/adr/0009-subgroup-classes-explicit.md): the
  explicit `Finset` literal approach.
- Related: `Burnside/Marks.lean` (uses the classes to compute fixed
  points), `Burnside/Enumeration.lean` (uses the class sizes for
  Burnside's lemma).
-/

@[expose] public section

namespace ColumnarGSets.Burnside

open ColumnarGSets

abbrev GZ2 : Type := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)

instance : Group GZ2 := inferInstance
instance : Fintype GZ2 := inferInstance
instance : DecidableEq GZ2 := inferInstance

abbrev pId : Equiv.Perm (Fin 3) := 1
abbrev pSwap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
abbrev pSwap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
abbrev pSwap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
abbrev pCyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
abbrev pCycInv : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1

def repE : GZ2 := (pId, 1)
def repV : GZ2 := (pId, Multiplicative.ofAdd (1 : ZMod 2))
def repTau : GZ2 := (pSwap01, 1)
def repTauV : GZ2 := (pSwap01, Multiplicative.ofAdd (1 : ZMod 2))
def repOmega : GZ2 := (pCyc, 1)
def repOmegaV : GZ2 := (pCyc, Multiplicative.ofAdd (1 : ZMod 2))

def classE : Finset GZ2 := {repE}

def classV : Finset GZ2 := {repV}

def classTau : Finset GZ2 :=
  {(pSwap01, 1), (pSwap02, 1), (pSwap12, 1)}

def classTauV : Finset GZ2 :=
  {(pSwap01, Multiplicative.ofAdd 1),
   (pSwap02, Multiplicative.ofAdd 1),
   (pSwap12, Multiplicative.ofAdd 1)}

def classOmega : Finset GZ2 :=
  {(pCyc, 1), (pCycInv, 1)}

def classOmegaV : Finset GZ2 :=
  {(pCyc, Multiplicative.ofAdd 1), (pCycInv, Multiplicative.ofAdd 1)}

lemma card_classE : classE.card = 1 := by decide
lemma card_classV : classV.card = 1 := by decide
lemma card_classTau : classTau.card = 3 := by decide
lemma card_classTauV : classTauV.card = 3 := by decide
lemma card_classOmega : classOmega.card = 2 := by decide
lemma card_classOmegaV : classOmegaV.card = 2 := by decide

lemma sum_card_classes :
    classE.card + classV.card + classTau.card + classTauV.card +
      classOmega.card + classOmegaV.card = 12 := by
  rw [card_classE, card_classV, card_classTau, card_classTauV,
      card_classOmega, card_classOmegaV]

lemma classes_disjoint :
    (classE ∩ classV = ∅) ∧
    (classE ∩ classTau = ∅) ∧
    (classE ∩ classTauV = ∅) ∧
    (classE ∩ classOmega = ∅) ∧
    (classE ∩ classOmegaV = ∅) ∧
    (classV ∩ classTau = ∅) ∧
    (classV ∩ classTauV = ∅) ∧
    (classV ∩ classOmega = ∅) ∧
    (classV ∩ classOmegaV = ∅) ∧
    (classTau ∩ classTauV = ∅) ∧
    (classTau ∩ classOmega = ∅) ∧
    (classTau ∩ classOmegaV = ∅) ∧
    (classTauV ∩ classOmega = ∅) ∧
    (classTauV ∩ classOmegaV = ∅) ∧
    (classOmega ∩ classOmegaV = ∅) := by
  decide

lemma union_classes_eq_univ :
    classE ∪ classV ∪ classTau ∪ classTauV ∪ classOmega ∪ classOmegaV
      = (Finset.univ : Finset GZ2) := by
  decide

end ColumnarGSets.Burnside
