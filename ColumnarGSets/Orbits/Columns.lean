module

public import ColumnarGSets.Core.Chain
public import Mathlib.Data.Multiset.Basic

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}

/-- La `j`-ésima columna de una cadena. -/
def Chain.column (a : Chain A r k) (j : Fin r) : Column A k :=
  fun i => a i j

/-- El multiconjunto de las `r` columnas de `a`. -/
def Chain.cols (a : Chain A r k) : Multiset (Column A k) :=
  Finset.univ.val.map a.column

end ColumnarGSets.Core
