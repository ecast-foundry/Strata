module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Substrate: orbits of a product with a transitive factor

If `G` acts transitively on `X` and `H` is the stabilizer of a point
`b ∈ X`, the `G`-orbits of `X × Y` are the `H`-orbits of `Y`: every orbit
of pairs contains a pair `(b, y)`, and two such pairs are in one
`G`-orbit iff `y` and `y'` are in one `H`-orbit
(`card_orbits_prod_eq_stabilizer`).

For layered structures, `X` is the set of positions of one layer (a
**substrate**, or reference layer) and `Y` the stacks on it: counting
stacks up to the group of one layer (registries distinguished) is
counting stacks on a substrate up to the group of the scaffold, with the
substrate kept out of the reversal of the stack.

## Main definitions

- `orbitsProdEquiv`: the bijection `Y / H ≃ (X × Y) / G`.

## Main results

- **`card_orbits_prod_eq_stabilizer`**: `|(X × Y) / G| = |Y / H|`.

## References

- [ADR-0017](../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Framework

open MulAction

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- **The orbits of a product with a transitive factor**: the `H`-orbits of
`Y`, for `H` the stabilizer of `b`, are the `G`-orbits of `X × Y`. -/
noncomputable def orbitsProdEquiv (b : X) (htr : ∀ x : X, ∃ g : G, g • b = x)
    (H : Subgroup G) (hH : ∀ g : G, g ∈ H ↔ g • b = b) :
    Quotient (orbitRel H Y) ≃ Quotient (orbitRel G (X × Y)) := by
  refine Equiv.ofBijective
    (Quotient.map' (fun y => (b, y)) ?_) ⟨?_, ?_⟩
  · rintro y y' ⟨h, rfl⟩
    exact ⟨(h : G), Prod.ext ((hH h).1 h.2) rfl⟩
  · rintro ⟨y⟩ ⟨y'⟩ hyy
    obtain ⟨g, hg⟩ := Quotient.exact hyy
    have hgb : g • b = b := congrArg Prod.fst hg
    exact Quotient.sound ⟨⟨g, (hH g).2 hgb⟩, congrArg Prod.snd hg⟩
  · rintro ⟨x, y⟩
    obtain ⟨g, rfl⟩ := htr x
    exact ⟨Quotient.mk'' (g⁻¹ • y), Quotient.sound ⟨g⁻¹, Prod.ext (inv_smul_smul g b) rfl⟩⟩

/-- **`|(X × Y) / G| = |Y / H|`**. -/
theorem card_orbits_prod_eq_stabilizer (b : X) (htr : ∀ x : X, ∃ g : G, g • b = x)
    (H : Subgroup G) (hH : ∀ g : G, g ∈ H ↔ g • b = b) :
    Nat.card (Quotient (orbitRel G (X × Y))) = Nat.card (Quotient (orbitRel H Y)) :=
  (Nat.card_congr (orbitsProdEquiv b htr H hH)).symm

end Strata.Framework
