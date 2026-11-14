import ColumnarGSets.Valid
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic

namespace ColumnarGSets

open MulAction

/-- **Lema de Burnside** (re-export de Mathlib).

  Nota: `sum_card_fixedBy_eq_card_orbits_mul_card_group` tiene `G` como
  argumento implícito en esta versión de Mathlib; por eso se pasa con
  `(G := G)`. -/
theorem burnside_G (X : Type) [MulAction G X] [Fintype X] [DecidableEq X]
    [Fintype (Quotient (orbitRel G X))] :
    ∑ g : G, Fintype.card (fixedBy X g)
      = Fintype.card (Quotient (orbitRel G X)) * Fintype.card G :=
  sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) X

/-- **Fórmula del número de órbitas**: `|X/G| = (1/|G|) Σ_g |Fix(g)|`. -/
theorem card_orbits_formula (X : Type) [MulAction G X] [Fintype X] [DecidableEq X]
    [Fintype (Quotient (orbitRel G X))] :
    Fintype.card (Quotient (orbitRel G X))
      = (∑ g : G, Fintype.card (fixedBy X g)) / Fintype.card G := by
  have h := burnside_G X
  rw [card_G] at h
  rw [card_G, h]
  -- Goal: n = n * 12 / 12, con n = |X/G|.
  -- Conmutamos el producto y aplicamos `Nat.mul_div_cancel_left`
  -- en su dirección simétrica.
  rw [mul_comm (Fintype.card (Quotient (orbitRel G X))) 12]
  exact (Nat.mul_div_cancel_left _ (by norm_num : 0 < 12)).symm

/-! ### Instancia `Fintype` para el cociente sobre `XPL n`

  `XPL n` ya es `Fintype` (probado en `Valid.lean`). El cociente hereda
  `Fintype` vía `Quotient.fintype`, que requiere `DecidableRel` sobre
  `orbitRel G (XPL n)`. Bajo `Classical`, esto es automático. -/

noncomputable instance (n : ℕ) :
    Fintype (Quotient (orbitRel G (XPL n))) := by
  classical
  exact Quotient.fintype _

/-! ### Número de configuraciones PL inequivalentes -/

/-- Número de configuraciones PL inequivalentes de `n` capas. -/
noncomputable def S_PL (n : ℕ) : ℕ :=
  Fintype.card (Quotient (orbitRel G (XPL n)))

/-! ### Formas cerradas (Teorema 3.12)

  La verificación numérica de las formas cerradas requiere una versión
  **computable** de `κ` (actualmente `noncomputable` por el uso de
  `Fintype.equivFin` para el orden `s`). Con `κ` computable, se puede
  probar `S_PL n = <fórmula>` por `native_decide` para `n = 2, ..., 8`,
  y luego cerrar los casos generales por inducción/combinatoria fina.

  Fórmulas:
  * PL (`n` par):   `(3^{n/2}+1)(3^{n/2}+3)/12`
  * PL (`n` impar): `(3^{(n-1)/2}+1)^2/4` -/

end ColumnarGSets
