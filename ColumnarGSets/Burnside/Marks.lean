module

public import ColumnarGSets.Burnside.SubgroupClasses
public import ColumnarGSets.Instances.JAM.ValidRows
public import ColumnarGSets.Instances.JAM.ClosedForms
public import ColumnarGSets.Core.Action
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

set_option maxRecDepth 100000

@[expose] public section

namespace ColumnarGSets.Burnside

open ColumnarGSets
open ColumnarGSets.Instances.JAM

/-! ### Copia local de `allFuns`

  `allFuns` se importa de `ClosedForms.lean`, pero es una `abbrev` recursiva
  y su `unfold` cross-module no funciona para `native_decide`. Duplicamos
  la definición localmente para que el compilador pueda inlinear. -/

abbrev allFunsLocal : (n : ℕ) → List (Fin n → Fin 3)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
    (allFunsLocal n).flatMap (fun f =>
      (List.finRange 3).map (fun k =>
        fun i : Fin (n + 1) =>
          if h : i.val < n then f ⟨i.val, h⟩ else k))

abbrev GBool := JAMP × JAMK

abbrev repEB : GBool := (pId, false)
abbrev repVB : GBool := (pId, true)
abbrev repTauB : GBool := (pSwap01, false)
abbrev repTauVB : GBool := (pSwap01, true)
abbrev repOmegaB : GBool := (pCyc, false)
abbrev repOmegaVB : GBool := (pCyc, true)

abbrev tokenEqBool (a b : Token Unit) : Bool :=
  match a, b with
  | .zero, .zero => true
  | .pos (), .pos () => true
  | .neg (), .neg () => true
  | .fixed (), .fixed () => true
  | .pair () (), .pair () () => true
  | _, _ => false

abbrev chainEqBool (n : ℕ) (a b : Core.Chain (Token Unit) 3 n) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange 3).all (fun j => tokenEqBool (a.rows i j) (b.rows i j)))

abbrev fixCountPL (g : GBool) (n : ℕ) : ℕ :=
  ((allFunsLocal n).filter
    (fun f => chainEqBool n (g • (plChain n f)) (plChain n f))).length

/-! ### Verificación numérica contra `tab:fixed` (PL) -/

-- n = 2
example : fixCountPL repEB 2 = 9 := by native_decide
example : fixCountPL repVB 2 = 3 := by native_decide
example : fixCountPL repTauB 2 = 1 := by native_decide
example : fixCountPL repTauVB 2 = 3 := by native_decide
example : fixCountPL repOmegaB 2 = 0 := by native_decide
example : fixCountPL repOmegaVB 2 = 0 := by native_decide

-- n = 3
example : fixCountPL repEB 3 = 27 := by native_decide
example : fixCountPL repVB 3 = 9 := by native_decide
example : fixCountPL repTauB 3 = 1 := by native_decide
example : fixCountPL repTauVB 3 = 3 := by native_decide
example : fixCountPL repOmegaB 3 = 0 := by native_decide
example : fixCountPL repOmegaVB 3 = 0 := by native_decide

-- n = 4
example : fixCountPL repEB 4 = 81 := by native_decide
example : fixCountPL repVB 4 = 9 := by native_decide
example : fixCountPL repTauB 4 = 1 := by native_decide
example : fixCountPL repTauVB 4 = 9 := by native_decide
example : fixCountPL repOmegaB 4 = 0 := by native_decide
example : fixCountPL repOmegaVB 4 = 0 := by native_decide

end ColumnarGSets.Burnside
