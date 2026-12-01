module

public import ColumnarGSets.Framework.Flip
public import ColumnarGSets.Framework.Columns
public import ColumnarGSets.Instances.JAM.Spec
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The square cell: `P = D₄` acting on four sites

The first instance of the framework whose site group is a **proper**
subgroup of `S_r`: four sites at the corners of a square cell, numbered
cyclically `0, 1, 2, 3` (elements of `ℤ/4`), permuted by the eight
symmetries of the square, `D₄ ≤ S₄` (8 of the 24 permutations). The
layer group is `ℤ/2` reversing the stack, with a vertical reflection of
the atoms (a flip spec): `|G| = 16` (paper `subsec:further-instances`).

Only vertical buckling is modelled here (atoms displaced along the
stacking axis), which `P` does not move. Lateral displacements would rotate
with `P` and need a group acting on the atoms through `P` as well (see the
local notes on the "double buckling").

## Main definitions

- `d4Act : DihedralGroup 4 →* Perm (ZMod 4)`: rotations `x ↦ x + i`,
  reflections `x ↦ −x − i`.
- `squareSpec A σ hσ`: the flip spec of the square cell over an alphabet
  `A` with vertical reflection `σ`; `sqPlanar`, `sqBuckled` with the JAM
  tokens.

## Main results

- `square_not_fullySymmetric`: `D₄` does not realize all of `S₄`.
- **`square_cols_not_complete`**: Theorem 3.10 fails for the square cell:
  the multiset of columns is not a complete invariant (by
  `fullySymmetric_iff_cols_complete`).

## References

- Paper §3 `subsec:further-instances`, `rem:P-vs-Sr`,
  `rem:P-general-thmcolms`.
-/

@[expose] public section

namespace ColumnarGSets.Instances.Square

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Instances.JAM DihedralGroup

/-! ## `D₄` acting on the corners -/

/-- A symmetry of the square as a permutation of the corners `ℤ/4`. -/
def d4Perm : DihedralGroup 4 → Equiv.Perm (ZMod 4)
  | r i => Equiv.addRight i
  | sr i => ⟨fun x => -x - i, fun x => -x - i, fun x => by ring, fun x => by ring⟩

/-- **`D₄` acting on the four corners.** -/
def d4Act : DihedralGroup 4 →* Equiv.Perm (ZMod 4) where
  toFun := d4Perm
  map_one' := by
    rw [one_def]
    ext x
    simp [d4Perm]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;> ext x <;>
      simp [d4Perm, Equiv.Perm.mul_apply, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;> ring

/-! ## The square flip spec -/

/-- **The square cell** over an alphabet `A` with vertical reflection `σ`. -/
def squareSpec (A : Type) (σ : Equiv.Perm A) (hσ : σ * σ = 1) : FlipSpec where
  A := A
  r := 4
  P := DihedralGroup 4
  colAct := d4Act
  σ := σ
  hσ := hσ

/-- The planar square cell with the JAM tokens (no vertical reflection). -/
abbrev sqPlanar (Atom : Type) : FlipSpec := squareSpec (Token Atom) 1 (mul_one 1)

/-- The buckled square cell with the JAM tokens (`v` flips `+ ↔ −`). -/
abbrev sqBuckled (Atom : Type) : FlipSpec :=
  squareSpec (Token Atom) (signPerm Atom) (by ext t; exact Token.sign_sign t)

instance {A σ hσ} : Fintype (squareSpec A σ hσ).P := inferInstanceAs (Fintype (DihedralGroup 4))
instance {A σ hσ} : DecidableEq (squareSpec A σ hσ).P :=
  inferInstanceAs (DecidableEq (DihedralGroup 4))

instance {A : Type} [Fintype A] {σ hσ} : Fintype (squareSpec A σ hσ).A := inferInstanceAs (Fintype A)
instance {A : Type} [DecidableEq A] {σ hσ} : DecidableEq (squareSpec A σ hσ).A :=
  inferInstanceAs (DecidableEq A)

lemma card_P {A σ hσ} : Nat.card (squareSpec A σ hσ).P = 8 := DihedralGroup.nat_card

/-! ## Theorem 3.10 fails for the square -/

/-- **`D₄` does not realize all permutations of the corners**: `|D₄| = 8 < 24`. -/
theorem square_not_fullySymmetric {A σ hσ} : ¬ (squareSpec A σ hσ).toSpec.FullySymmetric := by
  intro h
  have := Nat.card_le_card_of_surjective _ h
  change Nat.card (Equiv.Perm (Fin 4)) ≤ Nat.card (DihedralGroup 4) at this
  rw [Nat.card_perm, DihedralGroup.nat_card, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact absurd this (by decide)

/-- **Theorem 3.10 fails for the square cell**: chains with the same multiset
of columns need not be related by a symmetry of the square. (Any alphabet
with four distinct atoms; e.g. the JAM tokens.) -/
theorem square_cols_not_complete {A : Type} [DecidableEq A] {σ hσ} (e : Fin 4 → A)
    (he : Function.Injective e) :
    ¬ ∀ (k : ℕ) (a b : (squareSpec A σ hσ).toSpec.Chain k), a.cols = b.cols →
      ∃ p, ((p, 1) : (squareSpec A σ hσ).toSpec.P × (squareSpec A σ hσ).toSpec.K) • a = b :=
  fun h => square_not_fullySymmetric
    ((ColumnarSpec.fullySymmetric_iff_cols_complete (S := (squareSpec A σ hσ).toSpec) e he).2 h)

end ColumnarGSets.Instances.Square
