module

public import Strata.Framework.Flip
public import Strata.Instances.Rectangle.Options

/-!
# Test: stacks written by their interfaces

Suppose a layer admits `D` registries on top of any other, each of them the
same read from above and from below. With the bottom layer fixed, a stack of
`m + 1` layers is a word of `m` letters among `D`, and turning it over
reverses the word. This is a columnar `G`-set: one site, the alphabet
`Fin D`, every row valid, and a flip that acts only on the layers.

The number of stacks up to turning over is `(D^m + D^⌈m/2⌉) / 2`
(`orbits_interfaceWords`).

**SnSe** has `D = 4` stable registries (Mella, Cabellos, Mendoza and
Barraza-Lopez, arXiv:2610.05363v1, Table 1). The formula gives 4, 10, 40,
136, 544 stacks of 2 to 6 layers (`snse_six_layers`).

The same numbers count the buckled options of the rectangular cell
(`snse_eq_rectB`): four valid rows under a group of order 8, of which only a
flip combined with a site permutation fixes rows, as the `n`-glide of the
SnSe monolayer does.

## Main results

- **`orbits_interfaceWords`**: `2 · N = D^m + D^(m/2) · D^(m % 2)`.
- `snse_six_layers`: 544 stacks of six layers.
- **`snse_eq_rectB`**: `m + 1` layers of SnSe are as many as `m + 1` layers of
  the buckled diagonal option of the rectangular cell.
-/

@[expose] public section

namespace Strata.Test.InterfaceWords

open Strata Strata.Framework
open Strata.Framework.ColumnarSpec

/-- **Words of interfaces**: one site, `D` letters, no reflection of them. -/
abbrev wordSpec (D : ℕ) : FlipSpec where
  A := Fin D
  r := 1
  P := Equiv.Perm (Fin 1)
  siteAct := MonoidHom.id _
  σ := 1
  hσ := mul_one 1

variable (D : ℕ)

instance : Fintype (wordSpec D).P := inferInstanceAs (Fintype (Equiv.Perm (Fin 1)))
instance : Fintype (wordSpec D).A := inferInstanceAs (Fintype (Fin D))
instance : DecidableEq (wordSpec D).A := inferInstanceAs (DecidableEq (Fin D))

lemma card_P : Nat.card (wordSpec D).P = 1 := by
  change Nat.card (Equiv.Perm (Fin 1)) = 1
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- Every letter is a valid row. -/
abbrev allRows : RowSystem (wordSpec D).toSpec := ⊤

instance : DecidablePred (· ∈ allRows D) := fun _ => isTrue trivial

/-- No symmetry changes a letter. -/
lemma smul_row (g : (wordSpec D).G) (w : (wordSpec D).toSpec.Row) : g • w = w := by
  funext j
  have h : (wordSpec D).toSpec.toSpec.tokenAct g = 1 := by
    change involutionHom (1 : Equiv.Perm (Fin D)) (mul_one 1) g.2 = 1
    rcases Z2.eq_one_or_eq_v g.2 with h | h
    · rw [h, map_one]
    · rw [h, involutionHom_v]
  change (wordSpec D).toSpec.toSpec.tokenAct g (w _) = w j
  rw [h]
  exact congrArg w (Subsingleton.elim (α := Fin 1) _ _)

lemma fixRows_eq (g : (wordSpec D).G) :
    fixRows (S := (wordSpec D).toSpec.toSpec) (allRows D) g = D := by
  refine (natCard_fixRows (S := (wordSpec D).toSpec.toSpec) (allRows D) g).symm.trans ?_
  refine (Nat.card_congr (β := Fin 1 → Fin D)
    { toFun := fun w => w.1.1
      invFun := fun w => ⟨⟨w, trivial⟩, Subtype.ext (smul_row D g w)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]

/-- **Words of `m` interfaces up to reversal**: `2 N = D^m + D^⌈m/2⌉`. -/
theorem orbits_interfaceWords (m : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (wordSpec D).G ((allRows D).chains m))) * 2 =
      D ^ m + D ^ (m / 2) * D ^ (m % 2) := by
  have h := burnside_flip (S := (wordSpec D).toSpec.toSpec) (wordSpec D).eps (allRows D)
    (wordSpec D).isFlip m
  have hG : Nat.card (wordSpec D).toSpec.toSpec.G = 2 := by
    change Nat.card (wordSpec D).G = 2
    rw [FlipSpec.card_G, card_P]
  simp only [fixCount, fixRows_eq] at h
  rw [hG] at h
  refine h.trans ?_
  change ∑ g : Equiv.Perm (Fin 1) × Multiplicative (ZMod 2),
    (if g.2 = 1 then D ^ m else D ^ (m / 2) * D ^ (m % 2)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  change (if Multiplicative.ofAdd (0 : ZMod 2) = 1 then _ else _) +
    ((if Multiplicative.ofAdd (1 : ZMod 2) = 1 then _ else _) + 0) = _
  rw [ite_eq_left (by decide), ite_eq_right (by decide), add_zero]

/-- **Six layers of SnSe**: 544 stacks. -/
theorem snse_six_layers :
    Nat.card (Quotient (MulAction.orbitRel (wordSpec 4).G ((allRows 4).chains 5))) = 544 := by
  have h := orbits_interfaceWords 4 5
  norm_num at h
  omega

/-- **SnSe counts as a buckled option of the rectangular cell**: words of `m`
interfaces are as many as stacks of `m + 1` layers of `diagB`. -/
theorem snse_eq_rectB (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (Quotient (MulAction.orbitRel (wordSpec 4).G ((allRows 4).chains m))) =
      Nat.card (Quotient (MulAction.orbitRel (Instances.Rectangle.rectBuckled Unit).G
        (Instances.Rectangle.diagB.chains (m + 1)))) := by
  have h1 := orbits_interfaceWords 4 m
  have h2 := Instances.Rectangle.orbits_rectB (m + 1) (by omega) Instances.Rectangle.diagB
    Instances.Rectangle.profile_diagB
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega] at h1
    rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] at h2
    simp only [pow_succ, pow_zero] at h1 h2
    omega
  · rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] at h1
    rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1 + 1) % 2 = 0 by omega] at h2
    simp only [pow_succ, pow_zero] at h1 h2
    omega

/-- info: 'Strata.Test.InterfaceWords.snse_eq_rectB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms snse_eq_rectB

end Strata.Test.InterfaceWords
