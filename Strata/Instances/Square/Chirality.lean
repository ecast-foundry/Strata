module

public import Strata.Instances.Square.Options
public import Strata.Alphabets.FlipChirality

/-!
# Chiral and achiral stacks on the square cell

The proper symmetries are `G⁺ = D₄ × {e}` (`ColumnarSpec.properSub`): they
keep the layer order. A stack is achiral if an element that flips it fixes
it, chiral otherwise; chiral stacks come in enantiomeric pairs. The count
of achiral orbits is read off the improper half of the profile
(`ColumnarSpec.achiral_of_profile`); chiral pairs are the rest
(`ColumnarSpec.achiral_add_chiral`).

## Main results

- `achiral_adjP`, `achiral_diagP`, `achiral_adjB`, `achiral_diagB`: closed
  forms of `16 · a` for every `n ≥ 2` (every `n` for `diagP`).
- `achiral_adjP_eq_diagB`: the two options with the same profile have the
  same split.

## References

-/

@[expose] public section

namespace Strata.Instances.Square

open Strata Strata.Framework
open Strata.Framework.ColumnarSpec

variable (n : ℕ) (hn : 2 ≤ n)
include hn

/-- **Any option with the profile of adjacent, planar.** -/
theorem achiral_of_profileAdj {σ hσ} (R : RowSystem (sqSpec (Token Unit) σ hσ).toSpec)
    [DecidablePred (· ∈ R)]
    (hR : (Finset.univ : Finset (sqSpec (Token Unit) σ hσ).G).val.map
      (profile (sqSpec (Token Unit) σ hσ).eps R) = profileAdj) :
    16 * numAch (sqSpec (Token Unit) σ hσ).eps R n =
      2 * (4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2))) := by
  have h := achiral_of_profile R n (sqSpec (Token Unit) σ hσ).isFlip
    (sqSpec (Token Unit) σ hσ).eps_surjective
  rw [FlipSpec.card_G, card_P, hR] at h
  rw [show 16 = 2 * 8 from rfl, h]
  simp [fixImproper, zph n hn]
  ring

/-- **Adjacent, planar.** -/
theorem achiral_adjP :
    16 * numAch (sqPlanar Unit).eps adjP n =
      2 * (4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2))) :=
  achiral_of_profileAdj n hn adjP profile_adjP

/-- **Diagonal, buckled**: the profile of adjacent, planar. -/
theorem achiral_diagB :
    16 * numAch (sqBuckled Unit).eps diagB n =
      2 * (4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2))) :=
  achiral_of_profileAdj n hn diagB profile_diagB

omit hn in
/-- **Diagonal, planar**, for every `n`. -/
theorem achiral_diagP :
    16 * numAch (sqPlanar Unit).eps diagP n =
      2 * (4 * (2 ^ (n / 2) * 2 ^ (n % 2)) + 4 * (2 ^ (n / 2) * 0 ^ (n % 2))) := by
  have h := achiral_of_profile diagP n (sqPlanar Unit).isFlip (sqPlanar Unit).eps_surjective
  rw [FlipSpec.card_G, card_P, profile_diagP] at h
  rw [show 16 = 2 * 8 from rfl, h]
  simp [fixImproper]
  ring

/-- **Adjacent, buckled.** -/
theorem achiral_adjB :
    16 * numAch (sqBuckled Unit).eps adjB n =
      2 * (4 * (8 ^ (n / 2) * 0 ^ (n % 2)) + 2 * (8 ^ (n / 2) * 4 ^ (n % 2))) := by
  have h := achiral_of_profile adjB n (sqBuckled Unit).isFlip (sqBuckled Unit).eps_surjective
  rw [FlipSpec.card_G, card_P, profile_adjB] at h
  rw [show 16 = 2 * 8 from rfl, h]
  simp [fixImproper, zph n hn]
  ring

/-- Adjacent-planar and diagonal-buckled: the same number of achiral
orbits, hence of chiral pairs (`orbits_adjP`, `orbits_diagB`). -/
theorem achiral_adjP_eq_diagB :
    numAch (sqPlanar Unit).eps adjP n = numAch (sqBuckled Unit).eps diagB n :=
  Nat.eq_of_mul_eq_mul_left (by norm_num) ((achiral_adjP n hn).trans (achiral_diagB n hn).symm)

end Strata.Instances.Square
