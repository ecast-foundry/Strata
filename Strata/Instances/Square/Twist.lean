module

public import Strata.Instances.Square.NonIso
public import Strata.Framework.Twist

/-!
# Adjacent-planar and diagonal-buckled: isomorphic up to an automorphism

The adjacent-planar and diagonal-buckled options of the square cell have
the same number of orbits for every `n`, and are never isomorphic `G`-sets
(`not_chainsEquiv_adjP_diagB`). They are isomorphic **up to an
automorphism** of `D₄ × ℤ/2`: `sqTwist` sends `sr i ↦ sr (i + 1)` (the
outer automorphism of `D₄`, exchanging the reflections through edge
midpoints with the diagonal reflections), fixes the rotations, and sends
`m_z ↦ m_z · C₂` (`C₂ = r 2` the central half-turn). It keeps the action
on the layers and carries the stabilizer of the adjacent-planar row onto
that of the diagonal-buckled row, so `ColumnarSpec.card_orbits_twist`
gives the equality of counts by a bijection (`orbits_adjP_eq_diagB`).

The mechanism is that of the polar and antipolar layers of the PbO-type
cell (`Instances/PbO/Twist.lean`), where `m_z ↦ m_z · C₂z` exchanges the
mirror and the inversion. A brute-force search finds exactly two such
automorphisms here (`r ↦ r` and `r ↦ r³`, which differ by an inner one).

## Main definitions

- `sqTwist`: the automorphism.

## Main results

- `stab_sqTwist`: it carries one stabilizer onto the other.
- **`orbits_adjP_eq_diagB`**: the same counts, by the twisted bijection.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.Square

open Strata.Framework DihedralGroup

/-- `sr i ↦ sr (i + c)`, the rotations fixed. -/
def shiftRefl (c : ZMod 4) : DihedralGroup 4 → DihedralGroup 4
  | r i => r i
  | sr i => sr (i + c)

/-- The map underlying `sqTwist`, with shift `c`. -/
def sqTwistFun (c : ZMod 4) (g : DihedralGroup 4 × Multiplicative (ZMod 2)) :
    DihedralGroup 4 × Multiplicative (ZMod 2) :=
  (shiftRefl c g.1 * (if g.2 = 1 then 1 else r 2), g.2)

lemma sqTwistFun_left : ∀ g, sqTwistFun 3 (sqTwistFun 1 g) = g := by decide

lemma sqTwistFun_right : ∀ g, sqTwistFun 1 (sqTwistFun 3 g) = g := by decide

lemma sqTwistFun_mul : ∀ g h, sqTwistFun 1 (g * h) = sqTwistFun 1 g * sqTwistFun 1 h := by
  decide

/-- **The automorphism**: the outer automorphism of `D₄` on the reflections,
and `m_z ↦ m_z · C₂`. -/
def sqTwist : (sqPlanar Unit).G ≃* (sqBuckled Unit).G where
  toFun := sqTwistFun 1
  invFun := sqTwistFun 3
  left_inv := sqTwistFun_left
  right_inv := sqTwistFun_right
  map_mul' := sqTwistFun_mul

/-- It carries the stabilizer of the adjacent-planar row onto that of the
diagonal-buckled row. -/
theorem stab_sqTwist : ∀ g : (sqPlanar Unit).G,
    g • base_adjP = base_adjP ↔ sqTwist g • base_diagB = base_diagB := by
  decide +kernel

/-- **Same counts by a bijection**: for every number of layers, as many
adjacent-planar stacks as diagonal-buckled ones. -/
theorem orbits_adjP_eq_diagB (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (sqPlanar Unit).G (adjP.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (sqBuckled Unit).G (diagB.chains n))) :=
  ColumnarSpec.card_orbits_twist (S := (sqPlanar Unit).toSpec.toSpec)
    (S' := (sqBuckled Unit).toSpec.toSpec) sqTwist
    (fun w => (sqPlanar Unit).mem_generated_single base_adjP w)
    (fun w => (sqBuckled Unit).mem_generated_single base_diagB w)
    stab_sqTwist (fun _ _ => rfl) n

end Strata.Instances.Square
