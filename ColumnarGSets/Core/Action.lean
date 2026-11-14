module

public import ColumnarGSets.Core.Chain
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}
variable {P : Type} [Group P] {K : Type} [Group K]
variable [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]

/-- Acción de `P × K` sobre `Chain A r k`.

  `P` actúa sobre las columnas (`Fin r`), `K` sobre las filas (`Fin k`)
  y sobre el alfabeto (`A`). La acción es:

    `((π, σ) • c).rows i j = σ • (c.rows (σ⁻¹ • i) (π⁻¹ • j))`.

  Esta es la forma que generaliza la acción JAM:
  - `π : S_3` permuta las columnas.
  - `σ : Z/2` permuta las filas (`flip`) y actúa sobre cada token (`sign`).
-/
instance : MulAction (P × K) (Chain A r k) where
  smul g c :=
    { rows := fun i j => g.2 • (c.rows (g.2⁻¹ • i) (g.1⁻¹ • j)) }
  one_smul c := by
    ext i j
    simp
  mul_smul g h c := by
    ext i j
    simp only [Submonoid.smul_def, Prod.smul_mk, Prod.mk_mul_mk, mul_inv_rev,
               smul_inv_smul, mul_smul, Chain.mk.injEq]
    rfl

end ColumnarGSets.Core
