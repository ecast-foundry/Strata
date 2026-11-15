module

public import ColumnarGSets.Instances.JAM.ClosedForms
public import ColumnarGSets.Burnside.Marks
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Burnside

open ColumnarGSets
open ColumnarGSets.Instances.JAM

abbrev burnsideSumPL (n : ℕ) : ℕ :=
  3^n + 3^((n+1)/2) + 3 + 3 * 3^(n/2)

abbrev closedFormNumPL (n : ℕ) : ℕ :=
  if n % 2 = 0 then (3^(n/2) + 1) * (3^(n/2) + 3)
  else 3 * (3^((n-1)/2) + 1)^2

abbrev burnsideSumBPL (n : ℕ) : ℕ :=
  6^n + 6^((n+1)/2) + (if n % 2 = 0 then 3 * 6^(n/2) else 0)

abbrev closedFormNumBPL (n : ℕ) : ℕ :=
  if n % 2 = 0 then 6^n + 4 * 6^(n/2)
  else 6^n + 6^((n+1)/2)

abbrev burnsideSumBU (n : ℕ) : ℕ :=
  6^n + (if n % 2 = 0 then 6^(n/2) else 0) +
  (if n % 2 = 0 then 3 * 6^(n/2) else 6 * 6^(n/2))

abbrev closedFormNumBU (n : ℕ) : ℕ := closedFormNumBPL n

abbrev burnsideSumBBU (n : ℕ) : ℕ :=
  12^n + (if n % 2 = 0 then 12^(n/2) else 0) +
  (if n % 2 = 0 then 3 * 12^(n/2) else 0)

abbrev closedFormNumBBU (n : ℕ) : ℕ :=
  if n % 2 = 0 then 12^n + 4 * 12^(n/2)
  else 12^n

example : burnsideSumPL 2 = closedFormNumPL 2 := by native_decide
example : burnsideSumPL 3 = closedFormNumPL 3 := by native_decide
example : burnsideSumPL 4 = closedFormNumPL 4 := by native_decide
example : burnsideSumPL 5 = closedFormNumPL 5 := by native_decide
example : burnsideSumPL 6 = closedFormNumPL 6 := by native_decide
example : burnsideSumPL 7 = closedFormNumPL 7 := by native_decide
example : burnsideSumPL 8 = closedFormNumPL 8 := by native_decide

example : burnsideSumBPL 2 = closedFormNumBPL 2 := by native_decide
example : burnsideSumBPL 3 = closedFormNumBPL 3 := by native_decide
example : burnsideSumBPL 4 = closedFormNumBPL 4 := by native_decide
example : burnsideSumBPL 5 = closedFormNumBPL 5 := by native_decide
example : burnsideSumBPL 6 = closedFormNumBPL 6 := by native_decide
example : burnsideSumBPL 7 = closedFormNumBPL 7 := by native_decide

example : burnsideSumBU 2 = closedFormNumBU 2 := by native_decide
example : burnsideSumBU 3 = closedFormNumBU 3 := by native_decide
example : burnsideSumBU 4 = closedFormNumBU 4 := by native_decide
example : burnsideSumBU 5 = closedFormNumBU 5 := by native_decide
example : burnsideSumBU 6 = closedFormNumBU 6 := by native_decide
example : burnsideSumBU 7 = closedFormNumBU 7 := by native_decide

example : burnsideSumBBU 2 = closedFormNumBBU 2 := by native_decide
example : burnsideSumBBU 3 = closedFormNumBBU 3 := by native_decide
example : burnsideSumBBU 4 = closedFormNumBBU 4 := by native_decide
example : burnsideSumBBU 5 = closedFormNumBBU 5 := by native_decide
example : burnsideSumBBU 6 = closedFormNumBBU 6 := by native_decide
example : burnsideSumBBU 7 = closedFormNumBBU 7 := by native_decide

end ColumnarGSets.Burnside
