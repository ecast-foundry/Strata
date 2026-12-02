module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sigma

/-!
# OrbitCount: comparing and splitting orbit counts

Two tools for counting orbits without Burnside's lemma:

* **Transport**: a bijection `φ : X ≃ Y` compatible with a surjective
  homomorphism `π : G →* H` (`φ (g • x) = π g • φ x`) identifies the
  `G`-orbits of `X` with the `H`-orbits of `Y`, even when `G` and `H` are
  different groups (`orbitsEquivOfSurjective`).
* **Splitting**: a `G`-invariant function `f : X → ℕ` splits the orbits of
  `X` into the orbits of its fibres, each a `G`-set
  (`card_orbits_eq_sum_fibers`).

Used for periodic stacks (`Test/NecklacePrimitive.lean`): the stacks of
period `k` split by their minimal period `d ∣ k`, and those of minimal
period `d` are the primitive stacks of length `d`, for the group of
period `d`.

## Main definitions

- `orbitsEquivOfSurjective`: the transport of orbits.
- `fiber f hf d`: the `G`-invariant subset `{x | f x = d}`.

## Main results

- `card_orbits_eq_of_surjective`: equal numbers of orbits.
- **`card_orbits_eq_sum_fibers`**: `|X / G| = Σ_{d ∈ S} |f⁻¹(d) / G|`.
-/

@[expose] public section

namespace Strata.Framework

open MulAction

section Transport

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

/-- **Orbits along a surjective homomorphism and a compatible bijection.** -/
def orbitsEquivOfSurjective (π : G →* H) (hπ : Function.Surjective π) (φ : X ≃ Y)
    (hφ : ∀ (g : G) x, φ (g • x) = π g • φ x) :
    Quotient (orbitRel G X) ≃ Quotient (orbitRel H Y) :=
  Quotient.congr φ fun a b => by
    change a ∈ orbit G b ↔ φ a ∈ orbit H (φ b)
    rw [mem_orbit_iff, mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨π g, (hφ g b).symm⟩
    · rintro ⟨h, hh⟩
      obtain ⟨g, rfl⟩ := hπ h
      exact ⟨g, φ.injective ((hφ g b).trans hh)⟩

theorem card_orbits_eq_of_surjective (π : G →* H) (hπ : Function.Surjective π) (φ : X ≃ Y)
    (hφ : ∀ (g : G) x, φ (g • x) = π g • φ x) :
    Nat.card (Quotient (orbitRel G X)) = Nat.card (Quotient (orbitRel H Y)) :=
  Nat.card_congr (orbitsEquivOfSurjective π hπ φ hφ)

end Transport

section Split

variable {G X : Type*} [Group G] [MulAction G X] (f : X → ℕ) (hf : ∀ (g : G) x, f (g • x) = f x)

/-- The fibre `{x | f x = d}` of a `G`-invariant function, as a `G`-set. -/
def fiber (d : ℕ) : SubMulAction G X where
  carrier := {x | f x = d}
  smul_mem' g x hx := (hf g x).trans hx

/-- The invariant function on orbits. -/
def fiberIndex : Quotient (orbitRel G X) → ℕ :=
  Quotient.lift f fun a b h => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 h
    exact hf g b

/-- The orbits of a fibre are the orbits of `X` with that index. -/
noncomputable def fiberOrbitsEquiv (d : ℕ) :
    Quotient (orbitRel G (fiber f hf d)) ≃ {O : Quotient (orbitRel G X) // fiberIndex f hf O = d} where
  toFun := Quotient.lift (fun x => ⟨⟦x.1⟧, x.2⟩) fun a b h => by
    apply Subtype.ext
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 h
    exact Quotient.sound (mem_orbit_iff.2 ⟨g, rfl⟩)
  invFun O := ⟦⟨O.1.out, by
    have := O.2
    rw [← Quotient.out_eq O.1] at this
    exact this⟩⟧
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (Quotient.mk_out (s := orbitRel G X) x.1)
      exact mem_orbit_iff.2 ⟨g, Subtype.ext hg⟩
  right_inv O := Subtype.ext (Quotient.out_eq O.1)

/-- **Splitting the orbits along an invariant function**:
`|X / G| = Σ_{d ∈ S} |f⁻¹(d) / G|` when `f` takes values in `S`. -/
theorem card_orbits_eq_sum_fibers [Finite X] (S : Finset ℕ) (hS : ∀ x, f x ∈ S) :
    Nat.card (Quotient (orbitRel G X)) =
      ∑ d ∈ S, Nat.card (Quotient (orbitRel G (fiber f hf d))) := by
  classical
  let _ : Fintype (Quotient (orbitRel G X)) := Fintype.ofFinite _
  have hS' : ∀ O, fiberIndex f hf O ∈ S := fun O => by
    induction O using Quotient.inductionOn with
    | h x => exact hS x
  let e := Equiv.sigmaFiberEquiv (fun O : Quotient (orbitRel G X) =>
    (⟨fiberIndex f hf O, hS' O⟩ : S))
  rw [← Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Nat.card_congr (fiberOrbitsEquiv f hf d)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun O => by simp [Subtype.ext_iff])

end Split

end Strata.Framework
