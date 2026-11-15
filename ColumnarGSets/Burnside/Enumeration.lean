module

public import ColumnarGSets.Instances.JAM.ClosedForms
public import ColumnarGSets.Burnside.Marks
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Burnside

open ColumnarGSets
open ColumnarGSets.Instances.JAM

/-! ### Burnside numérico

  El Teorema 5.7 tiene dos niveles:
  1. **Numérico**: `S_n = (1/12) · sum_g |Fix(g)|`, donde la suma se agrupa
     por clases de conjugación con sus tamaños (1, 1, 3, 3, 2, 2).
  2. **Algebraico**: la suma se simplifica a una fórmula cerrada por paridad.

  En este módulo verificamos ambos numéricamente. La versión algebraica
  (para `n` arbitrario) se deja como deuda documentada. -/

/-- Suma de Burnside para PL (agrupada por clases):
  `3^n + 3^⌈n/2⌉ + 3·1 + 3·3^⌈(n-1)/2⌉ + 2·0 + 2·0`. -/
abbrev burnsideSumPL (n : ℕ) : ℕ :=
  3^n + 3^((n+1)/2) + 3 + 3 * 3^(n/2)

/-- **Numerador** de la fórmula cerrada del paper para PL, `12 · S_n^PL`:
  - `n` par:   `(3^(n/2)+1)(3^(n/2)+3)`
  - `n` impar: `3 · (3^((n-1)/2)+1)^2`

  (El `3·` del caso impar viene de que `S_n = (3^m+1)^2/4` y
  `12/4 = 3`.) -/
abbrev closedFormNumPL (n : ℕ) : ℕ :=
  if n % 2 = 0 then (3^(n/2) + 1) * (3^(n/2) + 3)
  else 3 * (3^((n-1)/2) + 1)^2

/-- Suma de Burnside para BPL (agrupada por clases):
  `6^n + 6^⌈n/2⌉ + 3·0 + 3·(if n even then 6^(n/2) else 0) + 0 + 0`. -/
abbrev burnsideSumBPL (n : ℕ) : ℕ :=
  6^n + 6^((n+1)/2) + (if n % 2 = 0 then 3 * 6^(n/2) else 0)

/-- **Numerador** de la fórmula cerrada del paper para BPL, `12 · S_n^BPL`:
  - `n` par:   `6^n + 4·6^(n/2)`
  - `n` impar: `6^n + 6^((n+1)/2)` -/
abbrev closedFormNumBPL (n : ℕ) : ℕ :=
  if n % 2 = 0 then 6^n + 4 * 6^(n/2)
  else 6^n + 6^((n+1)/2)

/-- Suma de Burnside para BU (agrupada por clases):
  `6^n + (if n even then 6^(n/2) else 0) + 0 +
   3·(if n even then 6^(n/2) else 2·6^((n-1)/2)) + 0 + 0`. -/
abbrev burnsideSumBU (n : ℕ) : ℕ :=
  6^n + (if n % 2 = 0 then 6^(n/2) else 0) +
  (if n % 2 = 0 then 3 * 6^(n/2) else 6 * 6^(n/2))

/-- **Numerador** de la fórmula cerrada del paper para BU, `12 · S_n^BU`.
  Coincide con BPL (contenido de `rem:bplbu` del paper). -/
abbrev closedFormNumBU (n : ℕ) : ℕ := closedFormNumBPL n

/-- Suma de Burnside para BBU (agrupada por clases):
  `12^n + (if n even then 12^(n/2) else 0) + 0 +
   3·(if n even then 12^(n/2) else 0) + 0 + 0`. -/
abbrev burnsideSumBBU (n : ℕ) : ℕ :=
  12^n + (if n % 2 = 0 then 12^(n/2) else 0) +
  (if n % 2 = 0 then 3 * 12^(n/2) else 0)

/-- **Numerador** de la fórmula cerrada del paper para BBU, `12 · S_n^BBU`:
  - `n` par:   `12^n + 4·12^(n/2)`
  - `n` impar: `12^n` -/
abbrev closedFormNumBBU (n : ℕ) : ℕ :=
  if n % 2 = 0 then 12^n + 4 * 12^(n/2)
  else 12^n

/-! ### Verificación: `burnsideSum = closedFormNum` (fórmula cerrada)

  Puramente aritmético, `native_decide` cierra en todos los casos. -/

-- PL
example : burnsideSumPL 2 = closedFormNumPL 2 := by native_decide
example : burnsideSumPL 3 = closedFormNumPL 3 := by native_decide
example : burnsideSumPL 4 = closedFormNumPL 4 := by native_decide
example : burnsideSumPL 5 = closedFormNumPL 5 := by native_decide
example : burnsideSumPL 6 = closedFormNumPL 6 := by native_decide
example : burnsideSumPL 7 = closedFormNumPL 7 := by native_decide
example : burnsideSumPL 8 = closedFormNumPL 8 := by native_decide

-- BPL
example : burnsideSumBPL 2 = closedFormNumBPL 2 := by native_decide
example : burnsideSumBPL 3 = closedFormNumBPL 3 := by native_decide
example : burnsideSumBPL 4 = closedFormNumBPL 4 := by native_decide
example : burnsideSumBPL 5 = closedFormNumBPL 5 := by native_decide
example : burnsideSumBPL 6 = closedFormNumBPL 6 := by native_decide
example : burnsideSumBPL 7 = closedFormNumBPL 7 := by native_decide

-- BU
example : burnsideSumBU 2 = closedFormNumBU 2 := by native_decide
example : burnsideSumBU 3 = closedFormNumBU 3 := by native_decide
example : burnsideSumBU 4 = closedFormNumBU 4 := by native_decide
example : burnsideSumBU 5 = closedFormNumBU 5 := by native_decide
example : burnsideSumBU 6 = closedFormNumBU 6 := by native_decide
example : burnsideSumBU 7 = closedFormNumBU 7 := by native_decide

-- BBU
example : burnsideSumBBU 2 = closedFormNumBBU 2 := by native_decide
example : burnsideSumBBU 3 = closedFormNumBBU 3 := by native_decide
example : burnsideSumBBU 4 = closedFormNumBBU 4 := by native_decide
example : burnsideSumBBU 5 = closedFormNumBBU 5 := by native_decide
example : burnsideSumBBU 6 = closedFormNumBBU 6 := by native_decide
example : burnsideSumBBU 7 = closedFormNumBBU 7 := by native_decide

end ColumnarGSets.Burnside
