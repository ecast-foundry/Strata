module

public import Strata.Instances.Rectangle.Spec
public import Strata.Instances.Square.Options

/-!
# Illustrative options on the rectangular cell

Six options for the rectangular cell with vertical buckling, two atoms on
two corners and the other two corners empty (illustrations, not physical
input). On the square, "adjacent" was one configuration; the rectangle
splits it into **long edge** and **short edge**:

| option | base row | `q` |
|---|---|---|
| long edge, planar | `[+j, +j, 0, 0]` | 2 |
| short edge, planar | `[0, +j, +j, 0]` | 2 |
| diagonal, planar | `[+j, 0, +j, 0]` | 2 |
| long edge, buckled | `[+j, −j, 0, 0]` | 4 |
| short edge, buckled | `[0, +j, −j, 0]` | 4 |
| diagonal, buckled | `[+j, 0, −j, 0]` | 4 |

## Main results

- `card_*`: the values of `q`.
- **`short_not_long`**: the long-edge and short-edge rows have the same
  multiset of tokens and are adjacent pairs of the square, but lie in
  different orbits of `D₂`: the rectangle tells long from short edges.
- `profile_*`: the three planar options share one profile, and so do the
  three buckled ones.
- `orbits_rectP`, `orbits_rectB`: closed forms of `8 · |X_n / G|` for every
  `n ≥ 2`; equal within each family.

Whether options with equal counts are isomorphic `G`-sets is settled in
`Instances/Rectangle/NonIso.lean`.

## References

-/

@[expose] public section

namespace Strata.Instances.Rectangle

open Strata Strata.Framework Strata.Alphabets
open Strata.Framework.ColumnarSpec

/-! ## The options -/

/-- Long edge, planar: `[+j, +j, 0, 0]`. -/
abbrev longP : RowSystem (rectPlanar Unit).toSpec :=
  RowSystem.generated ((({![.pos (), .pos (), .zero, .zero]} : Finset (rectPlanar Unit).toSpec.Row)) : Set _)
/-- Short edge, planar: `[0, +j, +j, 0]`. -/
abbrev shortP : RowSystem (rectPlanar Unit).toSpec :=
  RowSystem.generated ((({![.zero, .pos (), .pos (), .zero]} : Finset (rectPlanar Unit).toSpec.Row)) : Set _)
/-- Diagonal, planar: `[+j, 0, +j, 0]`. -/
abbrev diagP : RowSystem (rectPlanar Unit).toSpec :=
  RowSystem.generated ((({![.pos (), .zero, .pos (), .zero]} : Finset (rectPlanar Unit).toSpec.Row)) : Set _)
/-- Long edge, buckled: `[+j, −j, 0, 0]`. -/
abbrev longB : RowSystem (rectBuckled Unit).toSpec :=
  RowSystem.generated ((({![.pos (), .neg (), .zero, .zero]} : Finset (rectBuckled Unit).toSpec.Row)) : Set _)
/-- Short edge, buckled: `[0, +j, −j, 0]`. -/
abbrev shortB : RowSystem (rectBuckled Unit).toSpec :=
  RowSystem.generated ((({![.zero, .pos (), .neg (), .zero]} : Finset (rectBuckled Unit).toSpec.Row)) : Set _)
/-- Diagonal, buckled: `[+j, 0, −j, 0]`. -/
abbrev diagB : RowSystem (rectBuckled Unit).toSpec :=
  RowSystem.generated ((({![.pos (), .zero, .neg (), .zero]} : Finset (rectBuckled Unit).toSpec.Row)) : Set _)

/-! ## Base rows: fixed rows counted on the group (kernel-checkable) -/

/-- The base row of `longP`. -/
abbrev base_longP : (rectPlanar Unit).toSpec.Row := ![.pos (), .pos (), .zero, .zero]
lemma fixRows_longP_eq (g : (rectPlanar Unit).G) : fixRows longP g = orbitFix base_longP g :=
  fixRows_eq_orbitFix longP base_longP (fun _ => mem_generated_singleton) g

/-- The base row of `shortP`. -/
abbrev base_shortP : (rectPlanar Unit).toSpec.Row := ![.zero, .pos (), .pos (), .zero]
lemma fixRows_shortP_eq (g : (rectPlanar Unit).G) : fixRows shortP g = orbitFix base_shortP g :=
  fixRows_eq_orbitFix shortP base_shortP (fun _ => mem_generated_singleton) g

/-- The base row of `diagP`. -/
abbrev base_diagP : (rectPlanar Unit).toSpec.Row := ![.pos (), .zero, .pos (), .zero]
lemma fixRows_diagP_eq (g : (rectPlanar Unit).G) : fixRows diagP g = orbitFix base_diagP g :=
  fixRows_eq_orbitFix diagP base_diagP (fun _ => mem_generated_singleton) g

/-- The base row of `longB`. -/
abbrev base_longB : (rectBuckled Unit).toSpec.Row := ![.pos (), .neg (), .zero, .zero]
lemma fixRows_longB_eq (g : (rectBuckled Unit).G) : fixRows longB g = orbitFix base_longB g :=
  fixRows_eq_orbitFix longB base_longB (fun _ => mem_generated_singleton) g

/-- The base row of `shortB`. -/
abbrev base_shortB : (rectBuckled Unit).toSpec.Row := ![.zero, .pos (), .neg (), .zero]
lemma fixRows_shortB_eq (g : (rectBuckled Unit).G) : fixRows shortB g = orbitFix base_shortB g :=
  fixRows_eq_orbitFix shortB base_shortB (fun _ => mem_generated_singleton) g

/-- The base row of `diagB`. -/
abbrev base_diagB : (rectBuckled Unit).toSpec.Row := ![.pos (), .zero, .neg (), .zero]
lemma fixRows_diagB_eq (g : (rectBuckled Unit).G) : fixRows diagB g = orbitFix base_diagB g :=
  fixRows_eq_orbitFix diagB base_diagB (fun _ => mem_generated_singleton) g

theorem card_longP : (Finset.univ.filter (· ∈ longP)).card = 2 :=
  (card_filter_mem_eq_fixRows_one longP).trans ((fixRows_longP_eq 1).trans (by decide +kernel))
theorem card_shortP : (Finset.univ.filter (· ∈ shortP)).card = 2 :=
  (card_filter_mem_eq_fixRows_one shortP).trans ((fixRows_shortP_eq 1).trans (by decide +kernel))
theorem card_diagP : (Finset.univ.filter (· ∈ diagP)).card = 2 :=
  (card_filter_mem_eq_fixRows_one diagP).trans ((fixRows_diagP_eq 1).trans (by decide +kernel))
theorem card_longB : (Finset.univ.filter (· ∈ longB)).card = 4 :=
  (card_filter_mem_eq_fixRows_one longB).trans ((fixRows_longB_eq 1).trans (by decide +kernel))
theorem card_shortB : (Finset.univ.filter (· ∈ shortB)).card = 4 :=
  (card_filter_mem_eq_fixRows_one shortB).trans ((fixRows_shortB_eq 1).trans (by decide +kernel))
theorem card_diagB : (Finset.univ.filter (· ∈ diagB)).card = 4 :=
  (card_filter_mem_eq_fixRows_one diagB).trans ((fixRows_diagB_eq 1).trans (by decide +kernel))

/-- A plain row as a row of the planar rectangular spec. -/
def rectRow (w : Fin 4 → Token Unit) : (rectPlanar Unit).toSpec.Row := w

/-- **The rectangle tells long from short edges**: the short-edge row
`[0, +j, +j, 0]` has the same tokens as the long-edge row `[+j, +j, 0, 0]`
(and both are adjacent pairs of the square, one orbit under `D₄`), but it is
not in its orbit under `D₂`. -/
theorem short_not_long :
    tokens (rectRow ![.zero, .pos (), .pos (), .zero]) =
      tokens (rectRow ![.pos (), .pos (), .zero, .zero]) ∧
    rectRow ![.zero, .pos (), .pos (), .zero] ∉ longP := by
  decide +kernel

/-! ## Profiles -/

/-- The profile shared by the three planar options. -/
abbrev profileRP : Multiset (Bool × ℕ × ℕ) :=
  {(true, 2, 2), (true, 2, 2), (true, 0, 2), (true, 0, 2),
   (false, 2, 2), (false, 2, 2), (false, 0, 2), (false, 0, 2)}

/-- The profile shared by the three buckled options. -/
abbrev profileRB : Multiset (Bool × ℕ × ℕ) :=
  {(true, 4, 4), (true, 0, 4), (true, 0, 4), (true, 0, 4),
   (false, 4, 4), (false, 0, 4), (false, 0, 4), (false, 0, 4)}

theorem profile_longP :
    (Finset.univ : Finset (rectPlanar Unit).G).val.map (profile (rectPlanar Unit).eps longP) =
      profileRP :=
  (profile_eq_orbit _ longP base_longP (fun _ => mem_generated_singleton)).trans
    (by decide +kernel)
theorem profile_shortP :
    (Finset.univ : Finset (rectPlanar Unit).G).val.map (profile (rectPlanar Unit).eps shortP) =
      profileRP :=
  (profile_eq_orbit _ shortP base_shortP (fun _ => mem_generated_singleton)).trans
    (by decide +kernel)
theorem profile_diagP :
    (Finset.univ : Finset (rectPlanar Unit).G).val.map (profile (rectPlanar Unit).eps diagP) =
      profileRP :=
  (profile_eq_orbit _ diagP base_diagP (fun _ => mem_generated_singleton)).trans
    (by decide +kernel)
theorem profile_longB :
    (Finset.univ : Finset (rectBuckled Unit).G).val.map (profile (rectBuckled Unit).eps longB) =
      profileRB :=
  (profile_eq_orbit _ longB base_longB (fun _ => mem_generated_singleton)).trans
    (by decide +kernel)
theorem profile_shortB :
    (Finset.univ : Finset (rectBuckled Unit).G).val.map (profile (rectBuckled Unit).eps shortB) =
      profileRB :=
  (profile_eq_orbit _ shortB base_shortB (fun _ => mem_generated_singleton)).trans
    (by decide +kernel)
theorem profile_diagB :
    (Finset.univ : Finset (rectBuckled Unit).G).val.map (profile (rectBuckled Unit).eps diagB) =
      profileRB :=
  (profile_eq_orbit _ diagB base_diagB (fun _ => mem_generated_singleton)).trans
    (by decide +kernel)

/-! ## Orbit counts -/

variable (n : ℕ) (hn : 2 ≤ n)
include hn

/-- **Planar options** (long edge, short edge, diagonal): the same count. -/
theorem orbits_rectP (R : RowSystem (rectPlanar Unit).toSpec) [DecidablePred (· ∈ R)]
    (hR : (Finset.univ : Finset (rectPlanar Unit).G).val.map (profile (rectPlanar Unit).eps R) =
      profileRP) :
    Nat.card (Quotient (MulAction.orbitRel (rectPlanar Unit).G (R.chains n))) * 8 =
      2 * 2 ^ n + 2 * (2 ^ (n / 2) * 2 ^ (n % 2)) + 2 * (2 ^ (n / 2) * 0 ^ (n % 2)) := by
  have h := burnside_profile (rectPlanar Unit).eps R (rectPlanar Unit).isFlip n
  rw [FlipSpec.card_G, card_P_rect, hR] at h
  rw [show 8 = 2 * 4 from rfl, h]
  simp [fixOfProfile, Square.zp n hn]
  ring

/-- **Buckled options** (long edge, short edge, diagonal): the same count. -/
theorem orbits_rectB (R : RowSystem (rectBuckled Unit).toSpec) [DecidablePred (· ∈ R)]
    (hR : (Finset.univ : Finset (rectBuckled Unit).G).val.map (profile (rectBuckled Unit).eps R) =
      profileRB) :
    Nat.card (Quotient (MulAction.orbitRel (rectBuckled Unit).G (R.chains n))) * 8 =
      4 ^ n + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) + 4 ^ (n / 2) * 4 ^ (n % 2) := by
  have h := burnside_profile (rectBuckled Unit).eps R (rectBuckled Unit).isFlip n
  rw [FlipSpec.card_G, card_P_rect, hR] at h
  rw [show 8 = 2 * 4 from rfl, h]
  simp [fixOfProfile, Square.zp n hn]
  ring

end Strata.Instances.Rectangle
