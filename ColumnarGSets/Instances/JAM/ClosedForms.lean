module

public import ColumnarGSets.Instances.JAM.Instances
public import ColumnarGSets.Canonical.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets

abbrev ChainJAM (n : ℕ) := Core.Chain (Token Unit) 3 n

abbrev plRow (e : Fin 3) : Fin 3 → Token Unit :=
  fun i => if i = e then .zero else .pos ()

abbrev plChain (n : ℕ) (f : Fin n → Fin 3) : ChainJAM n :=
  ⟨fun i => plRow (f i)⟩

/-- Codificación de `Token Unit` a `ℕ` (rango), para que `dedup` use
  `DecidableEq ℕ` nativo en lugar de `DecidableEq (Token Unit)` derivada. -/
abbrev chainToNatList (n : ℕ) (c : ChainJAM n) : List ℕ :=
  (List.finRange n).flatMap (fun i =>
    (List.finRange 3).map (fun j => tokenUnitRank (c.rows i j)))

abbrev allFuns : (n : ℕ) → List (Fin n → Fin 3)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
    (allFuns n).flatMap (fun f =>
      (List.finRange 3).map (fun k =>
        fun i : Fin (n + 1) =>
          if h : i.val < n then f ⟨i.val, h⟩ else k))

abbrev κJAM (n : ℕ) (c : ChainJAM n) : ChainJAM n :=
  Core.κComputable (A := Token Unit) (r := 3) (k := n)
    (P := JAMP) (K := JAMK) allElems c

abbrev numOrbitsPL (n : ℕ) : ℕ :=
  ((allFuns n).map (fun f => chainToNatList n (κJAM n (plChain n f)))).dedup.length

/-! ### Verificación numérica contra el Teorema 5.7 del paper -/

example : numOrbitsPL 2 = 2 := by native_decide
example : numOrbitsPL 3 = 4 := by native_decide
example : numOrbitsPL 4 = 10 := by native_decide
example : numOrbitsPL 5 = 25 := by native_decide
example : numOrbitsPL 6 = 70 := by native_decide
example : numOrbitsPL 7 = 196 := by native_decide
example : numOrbitsPL 8 = 574 := by native_decide

end ColumnarGSets.Instances.JAM
