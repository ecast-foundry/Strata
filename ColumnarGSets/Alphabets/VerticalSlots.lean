module

public import ColumnarGSets.Alphabets.Slots
public import ColumnarGSets.Framework.Flip
public import Mathlib.Data.Fin.Rev
public meta import Mathlib.Data.Fintype.Card
public meta import ColumnarGSets.Alphabets.Slots

/-!
# Vertical buckling with several heights

A family of slot models for **vertical** buckling: each site offers the
heights `−L, …, −1, 0, 1, …, L` along the stacking axis (encoded as
`Fin (2L + 1)`, the plane being the middle level `L`); the vertical
reflection reverses the heights; an atom in the plane excludes every other
slot, while off-plane slots can be occupied together.

`L = 1` is the JAM slot model (`{+, 0, −}`); larger `L` model several
buckling amplitudes. Any of them plugs into a flip spec (`toFlipSpec`), e.g.
the square cell, so a new vertical buckling is just a new `L` (or another
slot model). Heights on a rational grid with common denominator `N` (the
idea of measuring every displacement in units of `1/N`) are exactly such a
model, as long as the set of heights is symmetric under the reflection.

Lateral (in-plane) displacements are *not* of this kind: they rotate with
the site group `P`, so the atoms must also be acted on by `P`, which a flip
spec does not allow.

## Main definitions

- `heightSlots L`: the slot model with `2L + 1` heights.
- `heightReflection L Atom`: the vertical reflection of its configurations.
- `heightFlip P colAct L Atom`: a flip spec with this alphabet.

## Main results

- `card_height_one`, `card_height_two`: `11` and `83` configurations for two
  species (`L = 1` reproduces the JAM count `1 + 3m + m²`; in general
  `(1 + m)^{2L} + m`).

## References

- Local notes `teoria-alfabetos.md` (Theorem A, slot models).
-/

@[expose] public section

namespace ColumnarGSets.Alphabets

open ColumnarGSets.Framework

/-- Two slots are compatible iff neither is the plane (the middle level). -/
def heightCompatible (L : ℕ) (s t : Fin (2 * L + 1)) : Prop := s.val ≠ L ∧ t.val ≠ L

instance (L : ℕ) : DecidableRel (heightCompatible L) := fun s t => by
  unfold heightCompatible; infer_instance

/-- The vertical reflection reverses the heights. -/
def heightAct (L : ℕ) : Multiplicative (ZMod 2) →* Equiv.Perm (Fin (2 * L + 1)) :=
  involutionHom Fin.revPerm (by ext i; simp)

/-- **The slot model with heights `−L, …, L`.** -/
def heightSlots (L : ℕ) : SlotModel where
  Slot := Fin (2 * L + 1)
  K := Multiplicative (ZMod 2)
  compatible := heightCompatible L
  slotAct := heightAct L
  compatible_iff h s t := by
    rcases Z2.eq_one_or_eq_v h with rfl | rfl
    · rw [map_one]; rfl
    · simp only [heightAct, involutionHom_v, Fin.revPerm_apply, heightCompatible, Fin.val_rev]
      omega

instance (L : ℕ) : Fintype (heightSlots L).Slot := inferInstanceAs (Fintype (Fin (2 * L + 1)))
instance (L : ℕ) : DecidableEq (heightSlots L).Slot := inferInstanceAs (DecidableEq (Fin (2 * L + 1)))
instance (L : ℕ) : DecidableRel (heightSlots L).compatible :=
  inferInstanceAs (DecidableRel (heightCompatible L))

instance (L : ℕ) (Atom : Type) [Fintype Atom] [DecidableEq Atom] :
    DecidableEq ((heightSlots L).Config Atom) := by
  unfold SlotModel.Config; infer_instance

/-- The vertical reflection of the configurations. -/
def heightReflection (L : ℕ) (Atom : Type) : Equiv.Perm ((heightSlots L).Config Atom) :=
  (heightSlots L).configPerm Atom (show (heightSlots L).K from Z2.v)

lemma heightReflection_mul_self (L : ℕ) (Atom : Type) :
    heightReflection L Atom * heightReflection L Atom = 1 := by
  have hv : (show (heightSlots L).K from Z2.v) * (show (heightSlots L).K from Z2.v) = 1 :=
    (by decide : (Z2.v : Multiplicative (ZMod 2)) * Z2.v = 1)
  exact (map_mul _ _ _).symm.trans ((congrArg _ hv).trans (map_one _))

/-- **A flip spec with vertical buckling on `2L + 1` heights**, for any site
group (`P`, `colAct`). -/
def heightFlip (P : Type) [Group P] {r : ℕ} (colAct : P →* Equiv.Perm (Fin r)) (L : ℕ)
    (Atom : Type) : FlipSpec where
  A := (heightSlots L).Config Atom
  r := r
  P := P
  colAct := colAct
  σ := heightReflection L Atom
  hσ := heightReflection_mul_self L Atom

/-- `L = 1`, two species: the 11 JAM tokens. -/
theorem card_height_one : Fintype.card ((heightSlots 1).Config (Fin 2)) = 11 := by
  native_decide

/-- `L = 2`, two species: `(1 + 2)^4 + 2 = 83` configurations. -/
theorem card_height_two : Fintype.card ((heightSlots 2).Config (Fin 2)) = 83 := by
  native_decide

end ColumnarGSets.Alphabets
