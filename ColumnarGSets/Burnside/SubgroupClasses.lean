module

public import ColumnarGSets.Instances.JAM.Instances
public import ColumnarGSets.GroupAction
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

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
