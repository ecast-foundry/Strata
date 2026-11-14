module

public import ColumnarGSets.Core.Chain
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}
variable {P : Type} [Group P] {K : Type} [Group K]
variable [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]

/-- Acción de `P × K` sobre `Chain A r k`.

  - `P` actúa sobre las columnas (`Fin r`),
  - `K` actúa sobre las filas (`Fin k`) y sobre el alfabeto (`A`).
-/
instance : MulAction (P × K) (Chain A r k) where
  smul g c := ⟨fun i j => g.2 • (c.rows (g.2⁻¹ • i) (g.1⁻¹ • j))⟩
  one_smul c := by
    apply Chain.ext
    funext i j
    show (1 : K) • (c.rows ((1 : K)⁻¹ • i) ((1 : P)⁻¹ • j)) = c.rows i j
    simp
  mul_smul g h c := by
    apply Chain.ext
    funext i j
    show (g.2 * h.2) • (c.rows ((g.2 * h.2)⁻¹ • i) ((g.1 * h.1)⁻¹ • j))
       = g.2 • (h.2 • (c.rows (h.2⁻¹ • (g.2⁻¹ • i)) (h.1⁻¹ • (g.1⁻¹ • j))))
    rw [mul_inv_rev, mul_inv_rev]
    simp only [mul_smul]

end ColumnarGSets.Core
