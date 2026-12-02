module

public import Strata.Alphabets.Chirality
public import Strata.Framework.OrbitCount

/-!
# ChiralityTransport: moving and splitting achiral orbits

Companions of `Alphabets/Chirality.lean` and `Framework/OrbitCount.lean`.

## Main results

- `achiral_iff_of_map`, **`numAchiral_eq_of_map`**: achirality, and the number
  of achiral orbits, are transported by a bijection compatible with a
  surjective homomorphism that maps the proper symmetries exactly onto the
  proper ones (possibly between different groups).
- **`numAchiral_eq_sum_fibers`**: the achiral orbits split along an invariant
  function, like all orbits.
-/

@[expose] public section

namespace Strata.Alphabets

open MulAction

/-! ## Transporting and splitting the achiral orbits -/

section Transport

variable {G : Type*} [Group G] {X : Type*} [MulAction G X] (H : Subgroup G)
  {G' : Type*} [Group G'] {Y : Type*} [MulAction G' Y] (H' : Subgroup G')

/-- **Achirality is transported** by a bijection compatible with a surjective
homomorphism that maps the proper symmetries exactly onto the proper ones. -/
theorem achiral_iff_of_map (π : G →* G') (hπ : Function.Surjective π)
    (hH : ∀ g, g ∈ H ↔ π g ∈ H') (φ : X ≃ Y) (hφ : ∀ (g : G) x, φ (g • x) = π g • φ x) (x : X) :
    Achiral H x ↔ Achiral H' (φ x) := by
  constructor
  · rintro ⟨g, hg, hgH⟩
    refine ⟨π g, ?_, fun h => hgH ((hH g).2 h)⟩
    rw [mem_stabilizer_iff] at hg ⊢
    rw [← hφ, hg]
  · rintro ⟨h, hh, hhH⟩
    obtain ⟨g, rfl⟩ := hπ h
    refine ⟨g, ?_, fun hg => hhH ((hH g).1 hg)⟩
    rw [mem_stabilizer_iff] at hh ⊢
    exact φ.injective ((hφ g x).trans hh)

/-- **The number of achiral orbits is transported** along such a map. -/
theorem numAchiral_eq_of_map (hN : H.Normal) (hN' : H'.Normal) (π : G →* G')
    (hπ : Function.Surjective π) (hH : ∀ g, g ∈ H ↔ π g ∈ H') (φ : X ≃ Y)
    (hφ : ∀ (g : G) x, φ (g • x) = π g • φ x) :
    numAchiral (X := X) H hN = numAchiral (X := Y) H' hN' := by
  refine Strata.Framework.card_orbits_eq_of_surjective π hπ
    { toFun := fun x => ⟨φ x.1, (achiral_iff_of_map H H' π hπ hH φ hφ x.1).1 x.2⟩
      invFun := fun y => ⟨φ.symm y.1, (achiral_iff_of_map H H' π hπ hH φ hφ _).2
        (by rw [Equiv.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) } fun g x => ?_
  exact Subtype.ext (hφ g x.1)

/-- Achirality of a point of an invariant subset is achirality in `X`. -/
lemma achiral_subtype_iff (p : SubMulAction G X) (y : p) : Achiral H y ↔ Achiral H (y : X) := by
  constructor
  · rintro ⟨g, hg, hgH⟩
    exact ⟨g, by rw [mem_stabilizer_iff] at hg ⊢; exact congrArg Subtype.val hg, hgH⟩
  · rintro ⟨g, hg, hgH⟩
    exact ⟨g, by rw [mem_stabilizer_iff] at hg ⊢; exact Subtype.ext hg, hgH⟩

/-- **The achiral orbits split along an invariant function**, like all orbits
(`Framework/OrbitCount.lean`). -/
theorem numAchiral_eq_sum_fibers [Finite X] (hN : H.Normal) (f : X → ℕ)
    (hf : ∀ (g : G) x, f (g • x) = f x) (S : Finset ℕ) (hS : ∀ x, f x ∈ S) :
    numAchiral (X := X) H hN =
      ∑ d ∈ S, numAchiral (X := Strata.Framework.fiber f hf d) H hN := by
  rw [numAchiral, Strata.Framework.card_orbits_eq_sum_fibers (fun x : achiralSub (X := X) H hN =>
    f x.1) (fun g x => hf g x.1) S fun x => hS x.1]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Strata.Framework.card_orbits_eq_of_surjective (MonoidHom.id G) (fun g => ⟨g, rfl⟩)
    { toFun := fun x => ⟨⟨x.1.1, x.2⟩, (achiral_subtype_iff H _ _).2 x.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, (achiral_subtype_iff H _ y.1).1 y.2⟩, y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } fun _ _ => rfl

end Transport


end Strata.Alphabets
