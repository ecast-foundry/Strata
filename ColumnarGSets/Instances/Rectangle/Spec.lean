module

public import ColumnarGSets.Instances.Square.Spec
public import ColumnarGSets.Alphabets.SubgroupMarks
public meta import ColumnarGSets.Instances.Square.Spec

/-!
# The rectangular cell: `P = D₂` acting on four sites

A rectangular cell has its atoms on the four corners `ℤ/4` (in cyclic
order), with **long edges** `{0, 1}`, `{2, 3}` and **short edges** `{1, 2}`,
`{3, 0}`. Its symmetries are the symmetries of the square that keep the
long edges long:

`D₂ = {1, r², s r¹, s r³} ≤ D₄`,

the identity, the half turn `r²`, the reflection `s r³` (`0 ↔ 1`, `2 ↔ 3`:
it fixes each long edge) and the reflection `s r¹` (`0 ↔ 3`, `1 ↔ 2`: it
fixes each short edge). The quarter turns and the diagonal reflections are
lost. With vertical buckling, `G = D₂ × ℤ/2` has order 8.

The cell is built as a flip spec whose site group is the subgroup `D₂` of
`D₄`, acting through the square action `d4Act`; every counting result of
`Framework/Flip.lean` applies.

## Main definitions

- `d2Finset`, `D2`: the four symmetries of the rectangle, as a subgroup of
  `DihedralGroup 4`.
- `rectSpec A σ hσ`: the flip spec of the rectangular cell over an alphabet
  with vertical reflection `σ`; `rectPlanar`, `rectBuckled` with the JAM
  tokens.

## Main results

- `card_D2`: `|D₂| = 4`.
- `rect_not_fullySymmetric`: `D₂` does not realize all of `S₄`.
- **`rect_cols_not_complete`**: Theorem 3.10 fails for the rectangular cell.

## References

- Paper §3 `subsec:further-instances` (rectangular lattices, `|G| = 8`).
- `Instances/Square/Spec.lean` (the square cell, `P = D₄`).
-/

@[expose] public section

namespace ColumnarGSets.Instances.Rectangle

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Instances.JAM
  ColumnarGSets.Instances.Square ColumnarGSets.Alphabets DihedralGroup

/-! ## `D₂ ≤ D₄` -/

/-- The symmetries of the rectangle with long edges `{0, 1}` and `{2, 3}`. -/
def d2Finset : Finset (DihedralGroup 4) := {r 0, r 2, sr 1, sr 3}

/-- **`D₂`**: the symmetries of the rectangle, as a subgroup of `D₄`. -/
def D2 : Subgroup (DihedralGroup 4) :=
  finsetSubgroup d2Finset (by decide) (by decide) (by decide)

instance : DecidablePred (· ∈ D2) := fun g =>
  decidable_of_iff (g ∈ d2Finset) mem_finsetSubgroup.symm

lemma card_D2 : Nat.card D2 = 4 := by
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The elements of `D₂`, by name. -/
abbrev eR0 : D2 := ⟨r 0, by decide⟩
abbrev eR2 : D2 := ⟨r 2, by decide⟩
abbrev eSR1 : D2 := ⟨sr 1, by decide⟩
abbrev eSR3 : D2 := ⟨sr 3, by decide⟩

/-! ## The rectangular flip spec -/

/-- **The rectangular cell** over an alphabet `A` with vertical reflection `σ`. -/
def rectSpec (A : Type) (σ : Equiv.Perm A) (hσ : σ * σ = 1) : FlipSpec where
  A := A
  r := 4
  P := D2
  colAct := d4Act.comp D2.subtype
  σ := σ
  hσ := hσ

/-- The planar rectangular cell with the JAM tokens. -/
abbrev rectPlanar (Atom : Type) : FlipSpec := rectSpec (Token Atom) 1 (mul_one 1)

/-- The buckled rectangular cell with the JAM tokens (`v` flips `+ ↔ −`). -/
abbrev rectBuckled (Atom : Type) : FlipSpec :=
  rectSpec (Token Atom) (signPerm Atom) (by ext t; exact Token.sign_sign t)

instance {A σ hσ} : Fintype (rectSpec A σ hσ).P := inferInstanceAs (Fintype D2)
instance {A σ hσ} : DecidableEq (rectSpec A σ hσ).P := inferInstanceAs (DecidableEq D2)

instance {A : Type} [Fintype A] {σ hσ} : Fintype (rectSpec A σ hσ).A := inferInstanceAs (Fintype A)
instance {A : Type} [DecidableEq A] {σ hσ} : DecidableEq (rectSpec A σ hσ).A :=
  inferInstanceAs (DecidableEq A)

lemma card_P_rect {A σ hσ} : Nat.card (rectSpec A σ hσ).P = 4 := card_D2

/-! ## Theorem 3.10 fails for the rectangle -/

/-- **`D₂` does not realize all permutations of the corners**: `|D₂| = 4 < 24`. -/
theorem rect_not_fullySymmetric {A σ hσ} : ¬ (rectSpec A σ hσ).toSpec.FullySymmetric := by
  intro h
  have := Nat.card_le_card_of_surjective _ h
  change Nat.card (Equiv.Perm (Fin 4)) ≤ Nat.card D2 at this
  rw [Nat.card_perm, card_D2, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact absurd this (by decide)

/-- **Theorem 3.10 fails for the rectangular cell**: chains with the same
multiset of columns need not be related by a symmetry of the rectangle. -/
theorem rect_cols_not_complete {A : Type} [DecidableEq A] {σ hσ} (e : Fin 4 → A)
    (he : Function.Injective e) :
    ¬ ∀ (k : ℕ) (a b : (rectSpec A σ hσ).toSpec.Chain k), a.cols = b.cols →
      ∃ p, ((p, 1) : (rectSpec A σ hσ).toSpec.P × (rectSpec A σ hσ).toSpec.K) • a = b :=
  fun h => rect_not_fullySymmetric
    ((ColumnarSpec.fullySymmetric_iff_cols_complete (S := (rectSpec A σ hσ).toSpec) e he).2 h)

end ColumnarGSets.Instances.Rectangle
