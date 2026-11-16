module

public import ColumnarGSets.Valid
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Tactic

/-!
# Burnside: legacy Burnside lemma and the PL orbit count `S_PL`

**Legacy status**: This module contains the legacy version of Burnside's
lemma applied to the JAM group, and the `S_PL n` orbit count for the PL
case. It is partially superseded by `Burnside/Enumeration.lean` (the
general Burnside sums for all 4 options) and by
`Burnside/SubgroupClasses.lean` (the explicit conjugacy classes). Migration
pending ([ADR-0012](../../docs/adr/0012-legacy-migration-pending.md)).

## Main definitions

- `burnside_G`, `card_orbits_formula`: the Burnside lemma and the orbit
  count formula.
- `S_PL n := Fintype.card (Quotient (orbitRel G (XPL n)))`: the number of
  PL classes of length `n`.

## Main results

- `burnside_G`: `Σ_g |Fix(g)| = |X/G| · |G|` (re-exported from Mathlib).
- `card_orbits_formula`: `|X/G| = (1/|G|) Σ_g |Fix(g)|`.
- `S_PL` is defined as the cardinality of the quotient.

## Implementation notes

**The Burnside lemma `burnside_G`** is re-exported from Mathlib's
`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`, adapted to
the JAM group `G` and the PL chain set `XPL`. The re-export is a
zero-cost wrapper.

**The formula `card_orbits_formula`** is the "orbit count" version of
Burnside: `|X/G| = (1/|G|) Σ_g |Fix(g)|`. It is derived from
`burnside_G` by dividing by `|G| = 12`.

**`S_PL` is defined as the cardinality of `Quotient (orbitRel G (XPL n))`**.
The numerical value of `S_PL` is computed via `native_decide` in
`Burnside/Enumeration.lean` (the `closedFormNumPL` formula) and in
`Instances/JAM/ClosedForms.lean` (the `numOrbitsPL` function). This module
provides the `S_PL` definition and the Burnside lemma, not the numerical
values.

## References

- Paper §5, Lemma 5.2 (Burnside lemma).
- Paper §5, Theorem 5.7 (`thm:closed`, closed forms).
- [ADR-0011](../../docs/adr/0011-burnside-numerical-vs-algebraic.md):
  numerical vs algebraic Burnside.
- [ADR-0012](../../docs/adr/0012-legacy-migration-pending.md): migration
  plan.
- Related: `Burnside/SubgroupClasses.lean` (the 6 classes),
  `Burnside/Marks.lean` (the marks `|Fix(g)|`),
  `Burnside/Enumeration.lean` (the closed forms),
  `Instances/JAM/ClosedForms.lean` (numerical `numOrbitsPL`).
-/

@[expose] public section

namespace ColumnarGSets

open MulAction

theorem burnside_G (X : Type) [MulAction G X] [Fintype X] [DecidableEq X]
    [Fintype (Quotient (orbitRel G X))] :
    ∑ g : G, Fintype.card (fixedBy X g)
      = Fintype.card (Quotient (orbitRel G X)) * Fintype.card G :=
  sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) X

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

noncomputable def S_PL (n : ℕ) : ℕ :=
  Fintype.card (Quotient (orbitRel G (XPL n)))

end ColumnarGSets
