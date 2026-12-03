module

public import Strata.Instances.Rectangle.NonIso
public import Strata.Framework.Twist

/-!
# Long edge, short edge, diagonal: isomorphic up to an automorphism

Within each family (planar, buckled) the three options of the rectangular
cell have the same number of orbits for every `n` (`orbits_rectP`,
`orbits_rectB`). The planar ones are never isomorphic `G`-sets, and the
buckled ones only for even `n` (`Instances/Rectangle/NonIso.lean`). All of
them are isomorphic **up to an automorphism** of `G = D₂ × ℤ/2`, for every
`n`.

The three non-identity elements of `D₂ ≅ (ℤ/2)²` (`s r³`, `s r¹`, `r²`) are
the symmetries that keep, respectively, the long-edge, short-edge and
diagonal pairs of corners. `Aut(D₂) = S₃` permutes them freely; since
`D₂` is abelian these automorphisms are all outer, so no symmetry of the
rectangle realizes them. The swap of two of them, times the identity on
`ℤ/2` (`rectTwist`), keeps the action on the layers and on the tokens (both
go through the `ℤ/2` factor only) and carries the stabilizer of one base
row onto that of the other:

| family | long edge | short edge | diagonal |
|---|---|---|---|
| planar | `⟨s r³⟩ × ℤ/2` | `⟨s r¹⟩ × ℤ/2` | `⟨r²⟩ × ℤ/2` |
| buckled | `⟨(s r³, v)⟩` | `⟨(s r¹, v)⟩` | `⟨(r², v)⟩` |

So `ColumnarSpec.card_orbits_twist` gives the six equalities of counts by
bijections. This settles, as theorems, what was evaluated before: every
pair of rectangular options with the same profile is a twist. For the
buckled family and even `n` there is moreover a genuine isomorphism of
`G`-sets (the Marks Lemma); for odd `n` only the twisted one.

## Main definitions

- `swapD2 a b`: the automorphism of `D₂` exchanging `a` and `b`.
- `rectTwistP`, `rectTwistB`: `swapD2 a b × id` on the planar and buckled
  groups.

## Main results

- `stab_*`: each twist carries one stabilizer onto the other.
- **`orbits_longP_eq_shortP`**, **`orbits_longP_eq_diagP`**,
  **`orbits_shortP_eq_diagP`**, and the same for the buckled options: the
  same counts for every `n`, by twisted bijections.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.Rectangle

open Strata Strata.Framework Strata.Alphabets

/-! ## The automorphisms -/

/-- The map of `D₂` exchanging `a` and `b` (an automorphism when `a`, `b`
are distinct non-identity elements). -/
def swapD2 (a b x : D2) : D2 := if x = a then b else if x = b then a else x

/-- `swapD2 a b × id` on `D₂ × ℤ/2`. -/
def rectTwistFun (a b : D2) (g : D2 × Multiplicative (ZMod 2)) : D2 × Multiplicative (ZMod 2) :=
  (swapD2 a b g.1, g.2)

lemma rectTwistFun_invol : ∀ a b g, rectTwistFun a b (rectTwistFun a b g) = g := by decide

/-- The three swaps are multiplicative. -/
lemma rectTwistFun_mul :
    (∀ g h, rectTwistFun eSR3 eSR1 (g * h) = rectTwistFun eSR3 eSR1 g * rectTwistFun eSR3 eSR1 h) ∧
    (∀ g h, rectTwistFun eSR3 eR2 (g * h) = rectTwistFun eSR3 eR2 g * rectTwistFun eSR3 eR2 h) ∧
    (∀ g h, rectTwistFun eSR1 eR2 (g * h) = rectTwistFun eSR1 eR2 g * rectTwistFun eSR1 eR2 h) := by
  decide

/-- **The planar twist** exchanging `a` and `b`. -/
def rectTwistP (a b : D2) (h : ∀ g g', rectTwistFun a b (g * g') =
    rectTwistFun a b g * rectTwistFun a b g') : (rectPlanar Unit).G ≃* (rectPlanar Unit).G where
  toFun := rectTwistFun a b
  invFun := rectTwistFun a b
  left_inv := rectTwistFun_invol a b
  right_inv := rectTwistFun_invol a b
  map_mul' := h

/-- **The buckled twist** exchanging `a` and `b`. -/
def rectTwistB (a b : D2) (h : ∀ g g', rectTwistFun a b (g * g') =
    rectTwistFun a b g * rectTwistFun a b g') : (rectBuckled Unit).G ≃* (rectBuckled Unit).G where
  toFun := rectTwistFun a b
  invFun := rectTwistFun a b
  left_inv := rectTwistFun_invol a b
  right_inv := rectTwistFun_invol a b
  map_mul' := h

/-! ## The stabilizers -/

theorem stab_longP_shortP : ∀ g : (rectPlanar Unit).G,
    g • base_longP = base_longP ↔
      rectTwistP eSR3 eSR1 rectTwistFun_mul.1 g • base_shortP = base_shortP := by
  decide +kernel

theorem stab_longP_diagP : ∀ g : (rectPlanar Unit).G,
    g • base_longP = base_longP ↔
      rectTwistP eSR3 eR2 rectTwistFun_mul.2.1 g • base_diagP = base_diagP := by
  decide +kernel

theorem stab_shortP_diagP : ∀ g : (rectPlanar Unit).G,
    g • base_shortP = base_shortP ↔
      rectTwistP eSR1 eR2 rectTwistFun_mul.2.2 g • base_diagP = base_diagP := by
  decide +kernel

theorem stab_longB_shortB : ∀ g : (rectBuckled Unit).G,
    g • base_longB = base_longB ↔
      rectTwistB eSR3 eSR1 rectTwistFun_mul.1 g • base_shortB = base_shortB := by
  decide +kernel

theorem stab_longB_diagB : ∀ g : (rectBuckled Unit).G,
    g • base_longB = base_longB ↔
      rectTwistB eSR3 eR2 rectTwistFun_mul.2.1 g • base_diagB = base_diagB := by
  decide +kernel

theorem stab_shortB_diagB : ∀ g : (rectBuckled Unit).G,
    g • base_shortB = base_shortB ↔
      rectTwistB eSR1 eR2 rectTwistFun_mul.2.2 g • base_diagB = base_diagB := by
  decide +kernel

/-! ## Same counts by twisted bijections -/

/-- **Long edge and short edge, planar**: the same counts for every `n`. -/
theorem orbits_longP_eq_shortP (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (rectPlanar Unit).G (longP.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (rectPlanar Unit).G (shortP.chains n))) :=
  ColumnarSpec.card_orbits_twist (S := (rectPlanar Unit).toSpec.toSpec)
    (S' := (rectPlanar Unit).toSpec.toSpec) (rectTwistP eSR3 eSR1 rectTwistFun_mul.1)
    (fun w => (rectPlanar Unit).mem_generated_single base_longP w)
    (fun w => (rectPlanar Unit).mem_generated_single base_shortP w)
    stab_longP_shortP (fun _ _ => rfl) n

/-- **Long edge and diagonal, planar**: the same counts for every `n`. -/
theorem orbits_longP_eq_diagP (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (rectPlanar Unit).G (longP.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (rectPlanar Unit).G (diagP.chains n))) :=
  ColumnarSpec.card_orbits_twist (S := (rectPlanar Unit).toSpec.toSpec)
    (S' := (rectPlanar Unit).toSpec.toSpec) (rectTwistP eSR3 eR2 rectTwistFun_mul.2.1)
    (fun w => (rectPlanar Unit).mem_generated_single base_longP w)
    (fun w => (rectPlanar Unit).mem_generated_single base_diagP w)
    stab_longP_diagP (fun _ _ => rfl) n

/-- **Short edge and diagonal, planar**: the same counts for every `n`. -/
theorem orbits_shortP_eq_diagP (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (rectPlanar Unit).G (shortP.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (rectPlanar Unit).G (diagP.chains n))) :=
  ColumnarSpec.card_orbits_twist (S := (rectPlanar Unit).toSpec.toSpec)
    (S' := (rectPlanar Unit).toSpec.toSpec) (rectTwistP eSR1 eR2 rectTwistFun_mul.2.2)
    (fun w => (rectPlanar Unit).mem_generated_single base_shortP w)
    (fun w => (rectPlanar Unit).mem_generated_single base_diagP w)
    stab_shortP_diagP (fun _ _ => rfl) n

/-- **Long edge and short edge, buckled**: the same counts for every `n`
(odd `n` included, where they are not isomorphic `G`-sets). -/
theorem orbits_longB_eq_shortB (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (rectBuckled Unit).G (longB.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (rectBuckled Unit).G (shortB.chains n))) :=
  ColumnarSpec.card_orbits_twist (S := (rectBuckled Unit).toSpec.toSpec)
    (S' := (rectBuckled Unit).toSpec.toSpec) (rectTwistB eSR3 eSR1 rectTwistFun_mul.1)
    (fun w => (rectBuckled Unit).mem_generated_single base_longB w)
    (fun w => (rectBuckled Unit).mem_generated_single base_shortB w)
    stab_longB_shortB (fun _ _ => rfl) n

/-- **Long edge and diagonal, buckled**: the same counts for every `n`. -/
theorem orbits_longB_eq_diagB (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (rectBuckled Unit).G (longB.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (rectBuckled Unit).G (diagB.chains n))) :=
  ColumnarSpec.card_orbits_twist (S := (rectBuckled Unit).toSpec.toSpec)
    (S' := (rectBuckled Unit).toSpec.toSpec) (rectTwistB eSR3 eR2 rectTwistFun_mul.2.1)
    (fun w => (rectBuckled Unit).mem_generated_single base_longB w)
    (fun w => (rectBuckled Unit).mem_generated_single base_diagB w)
    stab_longB_diagB (fun _ _ => rfl) n

/-- **Short edge and diagonal, buckled**: the same counts for every `n`. -/
theorem orbits_shortB_eq_diagB (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (rectBuckled Unit).G (shortB.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (rectBuckled Unit).G (diagB.chains n))) :=
  ColumnarSpec.card_orbits_twist (S := (rectBuckled Unit).toSpec.toSpec)
    (S' := (rectBuckled Unit).toSpec.toSpec) (rectTwistB eSR1 eR2 rectTwistFun_mul.2.2)
    (fun w => (rectBuckled Unit).mem_generated_single base_shortB w)
    (fun w => (rectBuckled Unit).mem_generated_single base_diagB w)
    stab_shortB_diagB (fun _ _ => rfl) n

end Strata.Instances.Rectangle
