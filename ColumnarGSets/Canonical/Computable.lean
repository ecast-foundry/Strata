module

public import ColumnarGSets.Core.Order
public import ColumnarGSets.Core.Action
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}
variable {P : Type} [Group P] {K : Type} [Group K]
variable [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
variable [LinearOrder A]

def κComputable (elems : List (P × K)) (a : Chain A r k) : Chain A r k :=
  elems.foldr (fun g acc => if chainLexLe (g • a) acc then (g • a) else acc) a

end ColumnarGSets.Core
