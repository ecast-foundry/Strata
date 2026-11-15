module

public import ColumnarGSets.Burnside.SubgroupClasses
public import ColumnarGSets.Instances.JAM.ValidRows
public import ColumnarGSets.Instances.JAM.ClosedForms
public import ColumnarGSets.GroupAction
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

set_option maxRecDepth 100000

@[expose] public section

namespace ColumnarGSets.Burnside

open ColumnarGSets
open ColumnarGSets.Instances.JAM

/-! ### `mkRowL` local (abbrev para native_decide) -/

abbrev mkRowL {A : Type} (a b c : Token A) : Fin 3 → Token A :=
  fun i => if i = 0 then a else if i = 1 then b else c

/-! ### Reps en `JAMP × JAMK` (con `Bool`), para `native_decide` -/

abbrev pIdL : Equiv.Perm (Fin 3) := 1
abbrev pSwap01L : Equiv.Perm (Fin 3) := Equiv.swap 0 1
abbrev pCycL : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2

abbrev GBool := JAMP × JAMK

abbrev repE_L : GBool := (pIdL, false)
abbrev repV_L : GBool := (pIdL, true)
abbrev repTau_L : GBool := (pSwap01L, false)
abbrev repTauV_L : GBool := (pSwap01L, true)
abbrev repOmega_L : GBool := (pCycL, false)
abbrev repOmegaV_L : GBool := (pCycL, true)

/-! ### Acción manual de `GBool` sobre `Core.Chain (Token A) 3 n` -/

abbrev applyG' {A : Type}
    (signFn : JAMK → Token A → Token A)
    (g : GBool) (n : ℕ) (c : Core.Chain (Token A) 3 n) : Core.Chain (Token A) 3 n :=
  ⟨fun i j =>
    let σ := g.2
    let π := g.1
    let i' : Fin n := if σ = false then i else Fin.rev i
    let j' : Fin 3 := π.symm j
    signFn σ (c.rows i' j')⟩

/-! ### Equality booleana -/

abbrev tokenEqBool1 (a b : Token Unit) : Bool :=
  match a, b with
  | .zero, .zero => true
  | .pos (), .pos () => true
  | .neg (), .neg () => true
  | .fixed (), .fixed () => true
  | .pair () (), .pair () () => true
  | _, _ => false

abbrev tokenEqBool2 (a b : Token (Fin 2)) : Bool :=
  match a, b with
  | .zero, .zero => true
  | .pos i, .pos j => i == j
  | .neg i, .neg j => i == j
  | .fixed i, .fixed j => i == j
  | .pair i j, .pair i' j' => i == i' && j == j'
  | _, _ => false

abbrev chainEqBool1 (n : ℕ) (a b : Core.Chain (Token Unit) 3 n) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange 3).all (fun j => tokenEqBool1 (a.rows i j) (b.rows i j)))

abbrev chainEqBool2 (n : ℕ) (a b : Core.Chain (Token (Fin 2)) 3 n) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange 3).all (fun j => tokenEqBool2 (a.rows i j) (b.rows i j)))

/-! ### Enumeración de `Fin n → Fin q` -/

abbrev allFunsQ : (n q : ℕ) → List (Fin n → Fin q)
  | 0, _ => [fun i => i.elim0]
  | n + 1, q =>
    (allFunsQ n q).flatMap (fun f =>
      (List.finRange q).map (fun k =>
        fun i : Fin (n + 1) =>
          if h : i.val < n then f ⟨i.val, h⟩ else k))

/-! ### PL: `Core.Chain (Token Unit) 3 n` -/

abbrev plRowOld (e : Fin 3) : Fin 3 → Token Unit :=
  fun i => if i = e then .zero else .pos ()

abbrev allFunsPL (n : ℕ) : List (Core.Chain (Token Unit) 3 n) :=
  (allFunsQ n 3).map (fun f => ⟨fun i => plRowOld (f i)⟩)

abbrev fixCountPL (g : GBool) (n : ℕ) : ℕ :=
  ((allFunsPL n).filter
    (fun c => chainEqBool1 n (applyG' (fun _ t => t) g n c) c)).length

/-! ### BPL: `Core.Chain (Token (Fin 2)) 3 n`, sign trivial -/

abbrev bplRow (k : Fin 6) : Fin 3 → Token (Fin 2) :=
  if k = 0 then mkRowL .zero (.pos 0) (.pos 1)
  else if k = 1 then mkRowL .zero (.pos 1) (.pos 0)
  else if k = 2 then mkRowL (.pos 0) .zero (.pos 1)
  else if k = 3 then mkRowL (.pos 1) .zero (.pos 0)
  else if k = 4 then mkRowL (.pos 0) (.pos 1) .zero
  else mkRowL (.pos 1) (.pos 0) .zero

abbrev allFunsBPL (n : ℕ) : List (Core.Chain (Token (Fin 2)) 3 n) :=
  (allFunsQ n 6).map (fun f => ⟨fun i => bplRow (f i)⟩)

abbrev fixCountBPL (g : GBool) (n : ℕ) : ℕ :=
  ((allFunsBPL n).filter
    (fun c => chainEqBool2 n (applyG' (fun _ t => t) g n c) c)).length

/-! ### BU: `Core.Chain (Token (Fin 2)) 3 n`, sign flip

  `signFn2` inline el match para evitar depender de `Token.sign`
  (que es `def` y no tiene IR nativo). -/

abbrev buRow (k : Fin 6) : Fin 3 → Token (Fin 2) :=
  if k = 0 then mkRowL .zero (.pos 0) (.neg 0)
  else if k = 1 then mkRowL .zero (.neg 0) (.pos 0)
  else if k = 2 then mkRowL (.pos 0) .zero (.neg 0)
  else if k = 3 then mkRowL (.neg 0) .zero (.pos 0)
  else if k = 4 then mkRowL (.pos 0) (.neg 0) .zero
  else mkRowL (.neg 0) (.pos 0) .zero

abbrev allFunsBU (n : ℕ) : List (Core.Chain (Token (Fin 2)) 3 n) :=
  (allFunsQ n 6).map (fun f => ⟨fun i => buRow (f i)⟩)

/-- Sign flip inline, sin depender de `Token.sign`. -/
abbrev signFn2 (c : JAMK) (t : Token (Fin 2)) : Token (Fin 2) :=
  if c = false then t
  else match t with
    | .zero => .zero
    | .pos i => .neg i
    | .neg i => .pos i
    | .fixed i => .fixed i
    | .pair i j => .pair j i

abbrev fixCountBU (g : GBool) (n : ℕ) : ℕ :=
  ((allFunsBU n).filter
    (fun c => chainEqBool2 n (applyG' signFn2 g n c) c)).length

/-! ### BBU: `Core.Chain (Token (Fin 2)) 3 n`, sign flip -/

abbrev bbuRow (k : Fin 12) : Fin 3 → Token (Fin 2) :=
  if k = 0 then mkRowL .zero (.pos 0) (.neg 1)
  else if k = 1 then mkRowL .zero (.neg 1) (.pos 0)
  else if k = 2 then mkRowL (.pos 0) .zero (.neg 1)
  else if k = 3 then mkRowL (.neg 1) .zero (.pos 0)
  else if k = 4 then mkRowL (.pos 0) (.neg 1) .zero
  else if k = 5 then mkRowL (.neg 1) (.pos 0) .zero
  else if k = 6 then mkRowL .zero (.neg 0) (.pos 1)
  else if k = 7 then mkRowL .zero (.pos 1) (.neg 0)
  else if k = 8 then mkRowL (.neg 0) .zero (.pos 1)
  else if k = 9 then mkRowL (.pos 1) .zero (.neg 0)
  else if k = 10 then mkRowL (.neg 0) (.pos 1) .zero
  else mkRowL (.pos 1) (.neg 0) .zero

abbrev allFunsBBU (n : ℕ) : List (Core.Chain (Token (Fin 2)) 3 n) :=
  (allFunsQ n 12).map (fun f => ⟨fun i => bbuRow (f i)⟩)

abbrev fixCountBBU (g : GBool) (n : ℕ) : ℕ :=
  ((allFunsBBU n).filter
    (fun c => chainEqBool2 n (applyG' signFn2 g n c) c)).length

/-! ### Verificación numérica contra `tab:fixed` -/

-- PL (q=3)
example : fixCountPL repE_L 2 = 9 := by native_decide
example : fixCountPL repV_L 2 = 3 := by native_decide
example : fixCountPL repTau_L 2 = 1 := by native_decide
example : fixCountPL repTauV_L 2 = 3 := by native_decide
example : fixCountPL repOmega_L 2 = 0 := by native_decide
example : fixCountPL repOmegaV_L 2 = 0 := by native_decide

example : fixCountPL repE_L 3 = 27 := by native_decide
example : fixCountPL repV_L 3 = 9 := by native_decide
example : fixCountPL repTau_L 3 = 1 := by native_decide
example : fixCountPL repTauV_L 3 = 3 := by native_decide
example : fixCountPL repOmega_L 3 = 0 := by native_decide
example : fixCountPL repOmegaV_L 3 = 0 := by native_decide

-- BPL (q=6)
example : fixCountBPL repE_L 2 = 36 := by native_decide
example : fixCountBPL repV_L 2 = 6 := by native_decide
example : fixCountBPL repTau_L 2 = 0 := by native_decide
example : fixCountBPL repTauV_L 2 = 6 := by native_decide
example : fixCountBPL repOmega_L 2 = 0 := by native_decide
example : fixCountBPL repOmegaV_L 2 = 0 := by native_decide

example : fixCountBPL repE_L 3 = 216 := by native_decide
example : fixCountBPL repV_L 3 = 36 := by native_decide
example : fixCountBPL repTau_L 3 = 0 := by native_decide
example : fixCountBPL repTauV_L 3 = 0 := by native_decide
example : fixCountBPL repOmega_L 3 = 0 := by native_decide
example : fixCountBPL repOmegaV_L 3 = 0 := by native_decide

-- BU (q=6)
example : fixCountBU repE_L 2 = 36 := by native_decide
example : fixCountBU repV_L 2 = 6 := by native_decide
example : fixCountBU repTau_L 2 = 0 := by native_decide
example : fixCountBU repTauV_L 2 = 6 := by native_decide
example : fixCountBU repOmega_L 2 = 0 := by native_decide
example : fixCountBU repOmegaV_L 2 = 0 := by native_decide

example : fixCountBU repE_L 3 = 216 := by native_decide
example : fixCountBU repV_L 3 = 0 := by native_decide
example : fixCountBU repTau_L 3 = 0 := by native_decide
example : fixCountBU repTauV_L 3 = 12 := by native_decide
example : fixCountBU repOmega_L 3 = 0 := by native_decide
example : fixCountBU repOmegaV_L 3 = 0 := by native_decide

-- BBU (q=12)
example : fixCountBBU repE_L 2 = 144 := by native_decide
example : fixCountBBU repV_L 2 = 12 := by native_decide
example : fixCountBBU repTau_L 2 = 0 := by native_decide
example : fixCountBBU repTauV_L 2 = 12 := by native_decide
example : fixCountBBU repOmega_L 2 = 0 := by native_decide
example : fixCountBBU repOmegaV_L 2 = 0 := by native_decide

example : fixCountBBU repE_L 3 = 1728 := by native_decide
example : fixCountBBU repV_L 3 = 0 := by native_decide
example : fixCountBBU repTau_L 3 = 0 := by native_decide
example : fixCountBBU repTauV_L 3 = 0 := by native_decide
example : fixCountBBU repOmega_L 3 = 0 := by native_decide
example : fixCountBBU repOmegaV_L 3 = 0 := by native_decide

end ColumnarGSets.Burnside
