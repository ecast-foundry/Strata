module

public import ColumnarGSets.Instances.Rectangle.Options
public import ColumnarGSets.Alphabets.FlipMarks
public meta import ColumnarGSets.Instances.Rectangle.Options

/-!
# Long edge, short edge, diagonal: same counts, which are isomorphic?

Within each family (planar, buckled) the three options of the rectangular
cell have the same profile, hence the same number of orbits for every `n`
(`orbits_rectP`, `orbits_rectB`). Whether they are the same `G`-set depends
on the family:

- **Planar: never.** Each option is singled out by the symmetry that fixes
  its rows while keeping the layers: `(s r³, 1)` fixes the two long-edge
  rows, `(s r¹, 1)` the two short-edge rows, `(r², 1)` the two diagonal
  rows, and none fixes a row of the other options. So the three planar
  options are pairwise non-isomorphic for every `n ≥ 1`.
- **Buckled: iff `n` is even.** No symmetry other than `1` that keeps the
  layers fixes a buckled row (flipping the sign is needed). The rows are
  told apart only by layer-reversing symmetries (`(s r³, v)`, `(s r¹, v)`,
  `(r², v)`), which matter only for the middle layer of an odd stack. For
  even `n` all marks coincide and Lemma 4.5 gives an isomorphism: the same
  dichotomy as BPL/BU in JAM (Prop. 5.10), now among three options.

Compare with the square cell (`Instances/Square/NonIso.lean`), where the
quarter turns already identify the long and short edges.

## Main results

- `not_chainsEquiv_longP_shortP`, `not_chainsEquiv_longP_diagP`,
  `not_chainsEquiv_shortP_diagP`: for every `n ≥ 1`.
- **`chainsEquiv_longB_shortB_iff`**, **`chainsEquiv_longB_diagB_iff`**,
  **`chainsEquiv_shortB_diagB_iff`**: isomorphic iff `n` is even (`n ≥ 2`).

## References

- Paper Prop. 5.10 (`prop:bplbu`), Lemma 4.5; `Alphabets/FlipMarks.lean`.
-/

@[expose] public section

namespace ColumnarGSets.Instances.Rectangle

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets

/-! ## The witnesses -/

/-- `(s r³, 1)`, `(s r¹, 1)`, `(r², 1)` in the planar group, and their
layer-reversing partners in the buckled group. -/
abbrev kSR3 : (rectPlanar Unit).G := (eSR3, 1)
abbrev kSR1 : (rectPlanar Unit).G := (eSR1, 1)
abbrev vSR3 : (rectBuckled Unit).G := (eSR3, Z2.v)
abbrev vSR1 : (rectBuckled Unit).G := (eSR1, Z2.v)

/-- Planar: who fixes which rows. -/
theorem fixRows_planar :
    (rectPlanar Unit).fixRows longP kSR3 = 2 ∧ (rectPlanar Unit).fixRows shortP kSR3 = 0 ∧
    (rectPlanar Unit).fixRows diagP kSR3 = 0 ∧
    (rectPlanar Unit).fixRows shortP kSR1 = 2 ∧ (rectPlanar Unit).fixRows diagP kSR1 = 0 := by
  simp only [fixRows_longP_eq, fixRows_shortP_eq, fixRows_diagP_eq]
  decide +kernel

/-- Buckled: who fixes which rows (`g² = 1` fixes all four). -/
theorem fixRows_buckled :
    (rectBuckled Unit).fixRows longB vSR3 = 4 ∧ (rectBuckled Unit).fixRows longB (vSR3 * vSR3) = 4 ∧
    (rectBuckled Unit).fixRows shortB vSR3 = 0 ∧ (rectBuckled Unit).fixRows diagB vSR3 = 0 ∧
    (rectBuckled Unit).fixRows shortB vSR1 = 4 ∧ (rectBuckled Unit).fixRows shortB (vSR1 * vSR1) = 4 ∧
    (rectBuckled Unit).fixRows diagB vSR1 = 0 := by
  simp only [fixRows_longB_eq, fixRows_shortB_eq, fixRows_diagB_eq]
  decide +kernel

/-- Buckled rows are free: a symmetry that keeps the layers and fixes a row
is the identity. -/
theorem free_buckled : ∀ g : (rectBuckled Unit).G, g.2 = 1 → g ≠ 1 →
    (rectBuckled Unit).fixRows longB g = 0 ∧ (rectBuckled Unit).fixRows shortB g = 0 ∧
      (rectBuckled Unit).fixRows diagB g = 0 := by
  simp only [fixRows_longB_eq, fixRows_shortB_eq, fixRows_diagB_eq]
  decide +kernel

lemma free_longB : FreeRows (rectBuckled Unit) longB := fun g h1 h2 => (free_buckled g h1 h2).1
lemma free_shortB : FreeRows (rectBuckled Unit) shortB := fun g h1 h2 => (free_buckled g h1 h2).2.1
lemma free_diagB : FreeRows (rectBuckled Unit) diagB := fun g h1 h2 => (free_buckled g h1 h2).2.2

lemma natCard_longB : Nat.card longB = 4 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact card_longB
lemma natCard_shortB : Nat.card shortB = 4 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact card_shortB
lemma natCard_diagB : Nat.card diagB = 4 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact card_diagB

lemma vSR_ne : ¬ vSR3.2 = 1 ∧ ¬ vSR1.2 = 1 := by decide

/-! ## Planar: pairwise non-isomorphic -/

/-- **Long edge and short edge, planar, are never isomorphic** (`n ≥ 1`):
`(s r³, 1)` fixes `2ⁿ` long-edge chains and no short-edge chain. -/
theorem not_chainsEquiv_longP_shortP (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ e : longP.chains n ≃ shortP.chains n, IsEquivariant (G := (rectPlanar Unit).G) e :=
  not_chainsEquiv_of_keep kSR3 rfl (by rw [fixRows_planar.1]; decide) fixRows_planar.2.1 n hn

/-- **Long edge and diagonal, planar, are never isomorphic** (`n ≥ 1`). -/
theorem not_chainsEquiv_longP_diagP (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ e : longP.chains n ≃ diagP.chains n, IsEquivariant (G := (rectPlanar Unit).G) e :=
  not_chainsEquiv_of_keep kSR3 rfl (by rw [fixRows_planar.1]; decide) fixRows_planar.2.2.1 n hn

/-- **Short edge and diagonal, planar, are never isomorphic** (`n ≥ 1`):
`(s r¹, 1)` fixes `2ⁿ` short-edge chains and no diagonal chain. -/
theorem not_chainsEquiv_shortP_diagP (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ e : shortP.chains n ≃ diagP.chains n, IsEquivariant (G := (rectPlanar Unit).G) e :=
  not_chainsEquiv_of_keep kSR1 rfl (by rw [fixRows_planar.2.2.2.1]; decide)
    fixRows_planar.2.2.2.2 n hn

/-! ## Buckled: isomorphic iff `n` is even -/

/-- **Long edge and short edge, buckled: isomorphic iff `n` is even** (`n ≥ 2`). -/
theorem chainsEquiv_longB_shortB_iff (n : ℕ) (hn : 2 ≤ n) :
    (∃ e : longB.chains n ≃ shortB.chains n, IsEquivariant (G := (rectBuckled Unit).G) e) ↔
      n % 2 = 0 :=
  chainsEquiv_iff_even_of_free free_longB free_shortB (natCard_longB.trans natCard_shortB.symm)
    vSR3 vSR_ne.1 (by rw [fixRows_buckled.1]; decide) (by rw [fixRows_buckled.2.1]; decide)
    fixRows_buckled.2.2.1 n hn

/-- **Long edge and diagonal, buckled: isomorphic iff `n` is even** (`n ≥ 2`). -/
theorem chainsEquiv_longB_diagB_iff (n : ℕ) (hn : 2 ≤ n) :
    (∃ e : longB.chains n ≃ diagB.chains n, IsEquivariant (G := (rectBuckled Unit).G) e) ↔
      n % 2 = 0 :=
  chainsEquiv_iff_even_of_free free_longB free_diagB (natCard_longB.trans natCard_diagB.symm)
    vSR3 vSR_ne.1 (by rw [fixRows_buckled.1]; decide) (by rw [fixRows_buckled.2.1]; decide)
    fixRows_buckled.2.2.2.1 n hn

/-- **Short edge and diagonal, buckled: isomorphic iff `n` is even** (`n ≥ 2`). -/
theorem chainsEquiv_shortB_diagB_iff (n : ℕ) (hn : 2 ≤ n) :
    (∃ e : shortB.chains n ≃ diagB.chains n, IsEquivariant (G := (rectBuckled Unit).G) e) ↔
      n % 2 = 0 :=
  chainsEquiv_iff_even_of_free free_shortB free_diagB (natCard_shortB.trans natCard_diagB.symm)
    vSR1 vSR_ne.2 (by rw [fixRows_buckled.2.2.2.2.1]; decide)
    (by rw [fixRows_buckled.2.2.2.2.2.1]; decide) fixRows_buckled.2.2.2.2.2.2 n hn

end ColumnarGSets.Instances.Rectangle
