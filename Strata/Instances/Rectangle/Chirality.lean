module

public import Strata.Instances.Rectangle.Options
public import Strata.Alphabets.FlipChirality

/-!
# Chiral and achiral stacks on the rectangular cell

As on the square (`Instances/Square/Chirality.lean`), with
`G⁺ = D₂ × {e}`. The three planar options share one profile and so do the
three buckled ones, so each family has one chiral/achiral split.

## Main results

- `achiral_rectP`, `achiral_rectB`: closed forms of `8 · a` for every
  `n`.

## References

-/

@[expose] public section

namespace Strata.Instances.Rectangle

open Strata Strata.Framework
open Strata.Framework.ColumnarSpec

variable (n : ℕ)

/-- **Planar options** (long edge, short edge, diagonal). -/
theorem achiral_rectP (R : RowSystem (rectPlanar Unit).toSpec) [DecidablePred (· ∈ R)]
    (hR : (Finset.univ : Finset (rectPlanar Unit).G).val.map (profile (rectPlanar Unit).eps R) =
      profileRP) :
    8 * numAch (rectPlanar Unit).eps R n =
      2 * (2 * (2 ^ (n / 2) * 2 ^ (n % 2)) + 2 * (2 ^ (n / 2) * 0 ^ (n % 2))) := by
  have h := achiral_of_profile R n (rectPlanar Unit).isFlip (rectPlanar Unit).eps_surjective
  rw [FlipSpec.card_G, card_P_rect, hR] at h
  rw [show 8 = 2 * 4 from rfl, h]
  simp [fixImproper]
  ring

/-- **Buckled options** (long edge, short edge, diagonal). -/
theorem achiral_rectB (R : RowSystem (rectBuckled Unit).toSpec) [DecidablePred (· ∈ R)]
    (hR : (Finset.univ : Finset (rectBuckled Unit).G).val.map (profile (rectBuckled Unit).eps R) =
      profileRB) :
    8 * numAch (rectBuckled Unit).eps R n =
      2 * (4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2))) := by
  have h := achiral_of_profile R n (rectBuckled Unit).isFlip (rectBuckled Unit).eps_surjective
  rw [FlipSpec.card_G, card_P_rect, hR] at h
  rw [show 8 = 2 * 4 from rfl, h]
  simp [fixImproper]
  ring

end Strata.Instances.Rectangle
