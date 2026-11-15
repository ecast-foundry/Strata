import ColumnarGSets.Core.Order

open ColumnarGSets.Core

-- Verificar que la instancia está disponible
#check @instLinearOrderChain

-- Test básico
example [LinearOrder ℕ] (a b : Chain ℕ 3 2) : a ≤ b ∨ b ≤ a :=
  le_total a b
