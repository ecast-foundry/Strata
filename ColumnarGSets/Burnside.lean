module

public import ColumnarGSets.Valid
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets

open MulAction

/-- **Lema de Burnside** (re-export de Mathlib). -/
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
  rw [mul_comm (Fintype.card (Quotient (orbitRel G X))) 12]
  exact (Nat.mul_div_cancel_left _ (by norm_num : 0 < 12)).symm

noncomputable instance (n : ℕ) :
    Fintype (Quotient (orbitRel G (XPL n))) := by
  classical
  exact Quotient.fintype _

/-- Número de configuraciones PL inequivalentes de `n` capas. -/
noncomputable def S_PL (n : ℕ) : ℕ :=
  Fintype.card (Quotient (orbitRel G (XPL n)))

end ColumnarGSets
