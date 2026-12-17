module

public import Strata.Instances.Square.Spec
public import Strata.Alphabets.RowOrbits

/-!
# Illustrative options on the square cell

Four options for the square cell with vertical buckling, chosen to exercise
what distinguishes `D₄` from `S₄` (they are illustrations, not physical
input): two atoms on **adjacent** or on **diagonal** corners, planar
(`+j, +j`) or buckled (`+j, −j`), the other two corners empty.

| option | base row | `q` |
|---|---|---|
| adjacent, planar | `[+j, +j, 0, 0]` | 4 |
| diagonal, planar | `[+j, 0, +j, 0]` | 2 |
| adjacent, buckled | `[+j, −j, 0, 0]` | 8 |
| diagonal, buckled | `[+j, 0, −j, 0]` | 4 |

## Main results

- `card_*`: the values of `q`.
- **`diag_not_adj`**: the adjacent and diagonal planar rows have the same
  multiset of tokens but lie in different orbits: the Column Theorem fails on a
  concrete row (cf. `square_cols_not_complete`). Under `S₄` they would be
  one orbit; under `D₄` "adjacent" and "diagonal" are distinct
  configurations.
- `orbits_*`: closed forms of `16 · |X_n / G|` for every `n ≥ 2`, from the
  profiles (`ColumnarSpec.burnside_profile`).
- `profile_adjP_eq_diagB`: the adjacent-planar and diagonal-buckled options
  have the same profile, hence the same number of orbits for every `n`;
  they are nevertheless never isomorphic `G`-sets
  (`not_chainsEquiv_adjP_diagB`, `Instances/Square/NonIso.lean`).

## References

-/

@[expose] public section

namespace Strata.Instances.Square

open Strata Strata.Framework Strata.Alphabets
open Strata.Framework.ColumnarSpec

/-! ## The options

Each option is the orbit of its base row (`rowsOf`). -/

/-- Adjacent, planar: `[+j, +j, 0, 0]`. -/
abbrev base_adjP : (sqPlanar Unit).toSpec.Row := ![.pos (), .pos (), .zero, .zero]
/-- Diagonal, planar: `[+j, 0, +j, 0]`. -/
abbrev base_diagP : (sqPlanar Unit).toSpec.Row := ![.pos (), .zero, .pos (), .zero]
/-- Adjacent, buckled: `[+j, −j, 0, 0]`. -/
abbrev base_adjB : (sqBuckled Unit).toSpec.Row := ![.pos (), .neg (), .zero, .zero]
/-- Diagonal, buckled: `[+j, 0, −j, 0]`. -/
abbrev base_diagB : (sqBuckled Unit).toSpec.Row := ![.pos (), .zero, .neg (), .zero]

@[inherit_doc base_adjP] abbrev adjP : RowSystem (sqPlanar Unit).toSpec := rowsOf base_adjP
@[inherit_doc base_diagP] abbrev diagP : RowSystem (sqPlanar Unit).toSpec := rowsOf base_diagP
@[inherit_doc base_adjB] abbrev adjB : RowSystem (sqBuckled Unit).toSpec := rowsOf base_adjB
@[inherit_doc base_diagB] abbrev diagB : RowSystem (sqBuckled Unit).toSpec := rowsOf base_diagB

/-! ## The number of valid rows `q`, counted on the group by the kernel -/

theorem card_adjP : (Finset.univ.filter (· ∈ adjP)).card = 4 :=
  (card_rowsOf base_adjP).trans (by decide +kernel)
theorem card_diagP : (Finset.univ.filter (· ∈ diagP)).card = 2 :=
  (card_rowsOf base_diagP).trans (by decide +kernel)
theorem card_adjB : (Finset.univ.filter (· ∈ adjB)).card = 8 :=
  (card_rowsOf base_adjB).trans (by decide +kernel)
theorem card_diagB : (Finset.univ.filter (· ∈ diagB)).card = 4 :=
  (card_rowsOf base_diagB).trans (by decide +kernel)

/-- A plain row as a row of the planar square spec. -/
def sqRow (w : Fin 4 → Token Unit) : (sqPlanar Unit).toSpec.Row := w

/-- **The Column Theorem fails on a concrete row**: the diagonal row
`[+j, 0, +j, 0]` has the same tokens as the adjacent row `[+j, +j, 0, 0]`
but is not in its orbit. -/
theorem diag_not_adj :
    tokens (sqRow ![.pos (), .zero, .pos (), .zero]) =
      tokens (sqRow ![.pos (), .pos (), .zero, .zero]) ∧
    sqRow ![.pos (), .zero, .pos (), .zero] ∉ adjP := by
  decide +kernel

/-! ## Profiles and orbit counts -/

/-- The profile shared by the adjacent-planar and diagonal-buckled options. -/
abbrev profileAdj : Multiset (Bool × ℕ × ℕ) :=
  {(true, 4, 4), (true, 0, 0), (true, 0, 4), (true, 0, 0), (true, 2, 4), (true, 0, 4),
   (true, 2, 4), (true, 0, 4),
   (false, 4, 4), (false, 0, 0), (false, 0, 4), (false, 0, 0), (false, 2, 4), (false, 0, 4),
   (false, 2, 4), (false, 0, 4)}

theorem profile_adjP :
    (Finset.univ : Finset (sqPlanar Unit).G).val.map (profile (sqPlanar Unit).eps adjP) =
      profileAdj :=
  (profile_rowsOf _ base_adjP).trans (by decide +kernel)

theorem profile_diagB :
    (Finset.univ : Finset (sqBuckled Unit).G).val.map (profile (sqBuckled Unit).eps diagB) =
      profileAdj :=
  (profile_rowsOf _ base_diagB).trans (by decide +kernel)

theorem profile_diagP :
    (Finset.univ : Finset (sqPlanar Unit).G).val.map (profile (sqPlanar Unit).eps diagP) =
      {(true, 2, 2), (true, 0, 2), (true, 2, 2), (true, 0, 2), (true, 2, 2), (true, 0, 2),
       (true, 2, 2), (true, 0, 2),
       (false, 2, 2), (false, 0, 2), (false, 2, 2), (false, 0, 2), (false, 2, 2), (false, 0, 2),
       (false, 2, 2), (false, 0, 2)} :=
  (profile_rowsOf _ base_diagP).trans (by decide +kernel)

theorem profile_adjB :
    (Finset.univ : Finset (sqBuckled Unit).G).val.map (profile (sqBuckled Unit).eps adjB) =
      {(true, 8, 8), (true, 0, 0), (true, 0, 8), (true, 0, 0), (true, 0, 8), (true, 0, 8),
       (true, 0, 8), (true, 0, 8),
       (false, 0, 8), (false, 0, 0), (false, 0, 8), (false, 0, 0), (false, 4, 8), (false, 0, 8),
       (false, 4, 8), (false, 0, 8)} :=
  (profile_rowsOf _ base_adjB).trans (by decide +kernel)

/-- Adjacent-planar and diagonal-buckled: **same profile**, hence the same
number of orbits for every `n`. -/
theorem profile_adjP_eq_diagB :
    (Finset.univ : Finset (sqPlanar Unit).G).val.map (profile (sqPlanar Unit).eps adjP) =
      (Finset.univ : Finset (sqBuckled Unit).G).val.map (profile (sqBuckled Unit).eps diagB) := by
  rw [profile_adjP, profile_diagB]

variable (n : ℕ) (hn : 2 ≤ n)
include hn

lemma zp : (0 : ℕ) ^ n = 0 := zero_pow (by omega)
lemma zph : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)

/-- **Any option with the profile of adjacent, planar.** -/
theorem orbits_of_profileAdj {σ hσ} (R : RowSystem (sqSpec (Token Unit) σ hσ).toSpec)
    [DecidablePred (· ∈ R)]
    (hR : (Finset.univ : Finset (sqSpec (Token Unit) σ hσ).G).val.map
      (profile (sqSpec (Token Unit) σ hσ).eps R) = profileAdj) :
    Nat.card (Quotient (MulAction.orbitRel (sqSpec (Token Unit) σ hσ).G (R.chains n))) * 16 =
      4 ^ n + 2 * 2 ^ n + 4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2)) := by
  have h := burnside_profile (sqSpec (Token Unit) σ hσ).eps R (sqSpec (Token Unit) σ hσ).isFlip n
  rw [FlipSpec.card_G, card_P, hR] at h
  rw [show 16 = 2 * 8 from rfl, h]
  simp [fixOfProfile, zp n hn, zph n hn]
  ring

/-- **Adjacent, planar.** -/
theorem orbits_adjP :
    Nat.card (Quotient (MulAction.orbitRel (sqPlanar Unit).G (adjP.chains n))) * 16 =
      4 ^ n + 2 * 2 ^ n + 4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2)) :=
  orbits_of_profileAdj n hn adjP profile_adjP

/-- **Diagonal, buckled**: the same count as adjacent, planar. -/
theorem orbits_diagB :
    Nat.card (Quotient (MulAction.orbitRel (sqBuckled Unit).G (diagB.chains n))) * 16 =
      4 ^ n + 2 * 2 ^ n + 4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2)) :=
  orbits_of_profileAdj n hn diagB profile_diagB

/-- **Diagonal, planar.** -/
theorem orbits_diagP :
    Nat.card (Quotient (MulAction.orbitRel (sqPlanar Unit).G (diagP.chains n))) * 16 =
      4 * 2 ^ n + 4 * (2 ^ (n / 2) * 2 ^ (n % 2)) + 4 * (2 ^ (n / 2) * 0 ^ (n % 2)) := by
  have h := burnside_profile (sqPlanar Unit).eps diagP (sqPlanar Unit).isFlip n
  rw [FlipSpec.card_G, card_P, profile_diagP] at h
  rw [show 16 = 2 * 8 from rfl, h]
  simp [fixOfProfile, zp n hn]
  ring

/-- **Adjacent, buckled.** -/
theorem orbits_adjB :
    Nat.card (Quotient (MulAction.orbitRel (sqBuckled Unit).G (adjB.chains n))) * 16 =
      8 ^ n + 4 * (8 ^ (n / 2) * 0 ^ (n % 2)) + 2 * (8 ^ (n / 2) * 4 ^ (n % 2)) := by
  have h := burnside_profile (sqBuckled Unit).eps adjB (sqBuckled Unit).isFlip n
  rw [FlipSpec.card_G, card_P, profile_adjB] at h
  rw [show 16 = 2 * 8 from rfl, h]
  simp [fixOfProfile, zp n hn, zph n hn]
  ring

end Strata.Instances.Square
