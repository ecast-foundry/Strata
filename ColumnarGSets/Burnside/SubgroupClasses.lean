module

public import ColumnarGSets.Instances.JAM.Instances
public import ColumnarGSets.GroupAction
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Burnside

open ColumnarGSets

/-! ### El grupo abstracto `G = S₃ × ℤ/2`

  Usamos `ZMod 2` (no `Bool`) para esta parte porque el paper usa `ℤ/2`
  explícitamente. `ZMod 2` y `Bool` son isomorfos, pero `ZMod 2` tiene
  mejor soporte en Mathlib para clases de conjugación. -/

abbrev GZ2 : Type := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)

instance : Group GZ2 := inferInstance
instance : Fintype GZ2 := inferInstance
instance : DecidableEq GZ2 := inferInstance

/-! ### Las 6 permutaciones de `Fin 3` -/

abbrev pId : Equiv.Perm (Fin 3) := 1
abbrev pSwap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
abbrev pSwap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
abbrev pSwap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
abbrev pCyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
abbrev pCycInv : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1

/-! ### Representantes y clases (construcción explícita)

  Construimos cada clase como `Finset` de literales. Esto hace que
  `decide` y `native_decide` funcionen (no dependen de `Finset.univ.image`,
  que es `noncomputable`). -/

def repE : GZ2 := (pId, 1)
def repV : GZ2 := (pId, Multiplicative.ofAdd (1 : ZMod 2))
def repTau : GZ2 := (pSwap01, 1)
def repTauV : GZ2 := (pSwap01, Multiplicative.ofAdd (1 : ZMod 2))
def repOmega : GZ2 := (pCyc, 1)
def repOmegaV : GZ2 := (pCyc, Multiplicative.ofAdd (1 : ZMod 2))

/-- Clase de conjugación de la identidad: `{(1, 1)}`. -/
def classE : Finset GZ2 := {repE}

/-- Clase de conjugación de `v`: `{(1, ofAdd 1)}`. -/
def classV : Finset GZ2 := {repV}

/-- Clase de conjugación de las 3 transposiciones (sin `v`). -/
def classTau : Finset GZ2 :=
  {(pSwap01, 1), (pSwap02, 1), (pSwap12, 1)}

/-- Clase de conjugación de las 3 transposiciones con `v`. -/
def classTauV : Finset GZ2 :=
  {(pSwap01, Multiplicative.ofAdd 1),
   (pSwap02, Multiplicative.ofAdd 1),
   (pSwap12, Multiplicative.ofAdd 1)}

/-- Clase de conjugación de los 2 tres-ciclos (sin `v`). -/
def classOmega : Finset GZ2 :=
  {(pCyc, 1), (pCycInv, 1)}

/-- Clase de conjugación de los 2 tres-ciclos con `v`. -/
def classOmegaV : Finset GZ2 :=
  {(pCyc, Multiplicative.ofAdd 1), (pCycInv, Multiplicative.ofAdd 1)}

/-! ### Tamaños de las clases -/

lemma card_classE : classE.card = 1 := by decide
lemma card_classV : classV.card = 1 := by decide
lemma card_classTau : classTau.card = 3 := by decide
lemma card_classTauV : classTauV.card = 3 := by decide
lemma card_classOmega : classOmega.card = 2 := by decide
lemma card_classOmegaV : classOmegaV.card = 2 := by decide

/-! ### Suma de tamaños -/

lemma sum_card_classes :
    classE.card + classV.card + classTau.card + classTauV.card +
      classOmega.card + classOmegaV.card = 12 := by
  rw [card_classE, card_classV, card_classTau, card_classTauV,
      card_classOmega, card_classOmegaV]

/-! ### Las clases son disjuntas y cubren `G`

  Verificadas por `decide`. La unión de las 6 clases tiene 12 elementos
  (1+1+3+3+2+2), que es `|G|`. -/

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

/-- La unión de las 6 clases es `G` (12 elementos). -/
lemma union_classes_eq_univ :
    classE ∪ classV ∪ classTau ∪ classTauV ∪ classOmega ∪ classOmegaV
      = (Finset.univ : Finset GZ2) := by
  decide

end ColumnarGSets.Burnside
