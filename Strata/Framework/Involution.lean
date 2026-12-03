module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Data.Fin.Rev

/-!
# Involution: homomorphisms out of `ℤ/2`

The layer group of a bilayer-type material is often `K = ℤ/2 = {e, v}`,
and its actions (on the layer indices, on the tokens) are each determined
by the image of `v`, which must be an involution. This module builds the
homomorphism `Multiplicative (ZMod 2) →* G` from any `σ : G` with
`σ * σ = 1`, so that instances specify an action by giving the involution
(e.g. `Fin.revPerm`, the sign flip) instead of a case table.

## Main definitions

- `Framework.involutionHom σ hσ : Multiplicative (ZMod 2) →* G`: the
  homomorphism sending the generator `ofAdd 1` to `σ`.
- `Framework.Z2.v`: the generator `ofAdd 1` of `Multiplicative (ZMod 2)`.

## Main results

- `involutionHom_v`: the generator goes to `σ`.
- `involutionHom_one`: the identity goes to `1` (`map_one`).
- `Z2.eq_one_or_eq_v`: every element of `ℤ/2` is `1` or `v`.

## Implementation notes

Built from Mathlib's universal properties, not by cases:
`ZMod.lift 2` (additive homs out of `ZMod 2` are additive homs out of `ℤ`
killing `2`) applied to `zmultiplesHom (Additive G) σ`, transported to
the multiplicative side by `AddMonoidHom.toMultiplicativeLeft`.

## References

- [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
-/

@[expose] public section

namespace Strata.Framework

variable {G : Type*} [Group G]

/-- The generator `v` of `ℤ/2`, written multiplicatively. -/
abbrev Z2.v : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- Every element of `ℤ/2` is `1` or the generator `v`. -/
lemma Z2.eq_one_or_eq_v (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = Z2.v := by
  obtain ⟨y, rfl⟩ : ∃ y : ZMod 2, Multiplicative.ofAdd y = x := ⟨x.toAdd, rfl⟩
  fin_cases y
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The additive hom `ℤ → Additive G`, `n ↦ σ ^ n`, kills `2` when `σ` is
an involution. -/
lemma zmultiplesHom_two_eq_zero (σ : G) (hσ : σ * σ = 1) :
    zmultiplesHom (Additive G) (Additive.ofMul σ) 2 = 0 := by
  show Additive.ofMul (σ ^ (2 : ℤ)) = Additive.ofMul 1
  rw [zpow_two, hσ]

/-- **The homomorphism `ℤ/2 →* G` determined by an involution `σ`.** -/
def involutionHom (σ : G) (hσ : σ * σ = 1) : Multiplicative (ZMod 2) →* G :=
  AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift 2 ⟨zmultiplesHom (Additive G) (Additive.ofMul σ),
      zmultiplesHom_two_eq_zero σ hσ⟩)

/-- The generator is sent to the involution. -/
@[simp] lemma involutionHom_v (σ : G) (hσ : σ * σ = 1) :
    involutionHom σ hσ Z2.v = σ := by
  show Additive.toMul (ZMod.lift 2 _ ((1 : ℤ) : ZMod 2)) = σ
  rw [ZMod.lift_coe]
  show σ ^ (1 : ℤ) = σ
  exact zpow_one σ

lemma involutionHom_one (σ : G) (hσ : σ * σ = 1) :
    involutionHom σ hσ 1 = 1 :=
  map_one _

/-- `v` reverses the stacking order of `k` layers. -/
def flipLayers (k : ℕ) : Multiplicative (ZMod 2) →* Equiv.Perm (Fin k) :=
  involutionHom Fin.revPerm (by ext i; simp)

lemma flipLayers_v {k : ℕ} : flipLayers k Z2.v = Fin.revPerm := by simp [flipLayers]

end Strata.Framework
