module

public import ColumnarGSets.Instances.JAM.Instances
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets

/-! ### Cadenas JAM y validez PL -/

/-- Cadena JAM de longitud `n`: `Chain (Token Unit) 3 n`. -/
abbrev ChainJAM (n : ℕ) := Chain (Token Unit) 3 n

/-- Predicado computable: la fila es una permutación de `[+0, +j, +j]`. -/
def isValidRowPL (r : Fin 3 → Token Unit) : Bool :=
  (r 0 == .zero && r 1 == .pos () && r 2 == .pos ()) ||
  (r 0 == .pos () && r 1 == .zero && r 2 == .pos ()) ||
  (r 0 == .pos () && r 1 == .pos () && r 2 == .zero)

/-- Predicado computable: todas las filas de la cadena son válidas para PL. -/
def isValidChainPL (n : ℕ) (c : ChainJAM n) : Bool :=
  (List.finRange n).all (fun i => isValidRowPL (c.rows i))

instance (n : ℕ) (c : ChainJAM n) : Decidable (isValidChainPL n c = true) :=
  inferInstance

/-- Conjunto de cadenas válidas PL de longitud `n`. -/
abbrev XPL (n : ℕ) := { c : ChainJAM n // isValidChainPL n c = true }

noncomputable instance (n : ℕ) : Fintype (XPL n) :=
  Subtype.fintype _

noncomputable instance (n : ℕ) : DecidableEq (XPL n) :=
  Classical.decEq _

/-! ### La versión JAM de `κ` -/

/-- `κ` instanciado a JAM: `A := Token Unit`, `r := 3`, `P := JAMP`, `K := JAMK`. -/
def κJAM (n : ℕ) (c : ChainJAM n) : ChainJAM n :=
  κComputable (A := Token Unit) (r := 3) (k := n)
    (P := JAMP) (K := JAMK) c

/-- Número de órbitas de `XPL n` bajo `JAMP × JAMK`, computado como el
  cardinal de la imagen de `κJAM` sobre `XPL n`. -/
def numOrbitsPL (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (XPL n)).image (fun c => κJAM n c.val)).card

/-! ### Verificación numérica contra el Teorema 5.7 del paper

  Los valores del paper son:
  `S_PL 2 = 2`, `S_PL 3 = 4`, `S_PL 4 = 10`, `S_PL 5 = 25`,
  `S_PL 6 = 70`, `S_PL 7 = 196`, `S_PL 8 = 574`.

  La verificación con `native_decide` es computacionalmente viable hasta
  `n = 8` (`|XPL n| = 3^n = 6561` cadenas, ×12 elementos del grupo). -/

example : numOrbitsPL 2 = 2 := by native_decide

example : numOrbitsPL 3 = 4 := by native_decide

example : numOrbitsPL 4 = 10 := by native_decide

example : numOrbitsPL 5 = 25 := by native_decide

-- Para n = 6, 7, 8, native_decide puede tardar más.
-- Se pueden descomentar cuando se quiera verificar:

-- example : numOrbitsPL 6 = 70 := by native_decide
-- example : numOrbitsPL 7 = 196 := by native_decide
-- example : numOrbitsPL 8 = 574 := by native_decide

end ColumnarGSets.Instances.JAM
