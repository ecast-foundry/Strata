module

public import Strata.Framework.Flip
public import Strata.Alphabets.Chirality

/-!
# Chirality of flip specs

For a flip spec through `ε : G →* ℤ/2` the proper symmetries are
`G⁺ = ker ε`: the elements that keep the layer order. An element that
flips the stack is improper, whatever it does to the sites and the tokens;
a vertical mirror that keeps the layer order is proper (`docs/NOTATION.md`
§6). When `ε` is onto, `G⁺` has index 2 and the chiral/achiral split of
`Alphabets/Chirality.lean` applies to the valid chains of every number of
layers. Through the cycle count, only the profile is needed:

  `|G| · a = 2 · Σ_{ε g ≠ 1} b_g^(n/2) · a_g^(n%2)`,
  `|G| · c + Σ_{ε g ≠ 1} |Fix(g)| = Σ_{ε g = 1} a_gⁿ`.

`ColumnarSpec` covers specs whose flip may permute the sites (the PbO-type
cell); `FlipSpec` is the product case `G = P × ℤ/2`, `ε = snd` (the square
and rectangular cells). The JAM version, with the same statements, is
`Instances/JAM/Chirality.lean`.

## Main definitions

- `properSub ε`, `FlipSpec.properSub`: `G⁺ = ker ε`.
- `numAch`, `numCh`: the numbers of achiral orbits and of chiral orbits
  (enantiomeric pairs) of the valid `n`-layer chains.
- `fixImproper`, `fixProper`: the improper and proper parts of a profile
  entry.

## Main results

- `achiral_of_profile`, `chiral_of_profile`, `achiral_add_chiral`, for
  `ColumnarSpec` and `FlipSpec`.

## References

- Hässelbarth–Kerber; Fujita (sphericity).
-/

@[expose] public section

namespace Strata.Framework

open Strata.Alphabets

/-- The improper part of a profile entry: `0` if the element keeps the
layer order. -/
def fixImproper (n : ℕ) (x : Bool × ℕ × ℕ) : ℕ :=
  if x.1 then 0 else x.2.2 ^ (n / 2) * x.2.1 ^ (n % 2)

/-- The proper part of a profile entry: `0` if the element flips the
stack. -/
def fixProper (n : ℕ) (x : Bool × ℕ × ℕ) : ℕ := if x.1 then x.2.1 ^ n else 0

/-! ## One group, flip through `ε` -/

namespace ColumnarSpec

variable {S : ColumnarSpec} (ε : S.G →* Multiplicative (ZMod 2))

/-- The proper symmetries `G⁺ = ker ε`: those keeping the layer order. -/
def properSub : Subgroup S.G := ε.ker

lemma mem_properSub {g : S.G} : g ∈ properSub ε ↔ ε g = 1 := MonoidHom.mem_ker

instance : DecidablePred (· ∈ properSub ε) := fun g =>
  decidable_of_iff (ε g = 1) (mem_properSub ε).symm

/-- `G⁺` has index 2 when `ε` is onto. -/
lemma index_properSub (hs : Function.Surjective ε) : (properSub ε).index = 2 := by
  rw [properSub, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top,
    Nat.card_eq_fintype_card]
  rfl

variable [Fintype S.A] [DecidableEq S.A] (R : RowSystem S) [DecidablePred (· ∈ R)] (n : ℕ)

/-- The number of achiral orbits of the valid `n`-layer chains. -/
noncomputable abbrev numAch : ℕ :=
  numAchiral (X := R.chains n) (properSub ε) (MonoidHom.normal_ker ε)

/-- The number of chiral orbits (enantiomeric pairs). -/
noncomputable abbrev numCh : ℕ :=
  numChiral (X := R.chains n) (properSub ε) (MonoidHom.normal_ker ε)

variable [Fintype S.G] {ε} (hε : S.IsFlip ε)
include hε

lemma sum_improper :
    ∑ g ∈ Finset.univ.filter (· ∉ properSub ε), Nat.card {x : R.chains n // g • x = x} =
      (((Finset.univ : Finset S.G).val.map (profile ε R)).map (fixImproper n)).sum := by
  rw [Multiset.map_map, Finset.sum_filter]
  refine (Finset.sum_eq_multiset_sum _ _).trans (congrArg _ (Multiset.map_congr rfl fun g _ => ?_))
  rw [natCard_fixed_chains ε R hε]
  by_cases h : ε g = 1 <;> simp [fixImproper, fixCount, profile, mem_properSub, h]

lemma sum_proper :
    ∑ g ∈ Finset.univ.filter (· ∈ properSub ε), Nat.card {x : R.chains n // g • x = x} =
      (((Finset.univ : Finset S.G).val.map (profile ε R)).map (fixProper n)).sum := by
  rw [Multiset.map_map, Finset.sum_filter]
  refine (Finset.sum_eq_multiset_sum _ _).trans (congrArg _ (Multiset.map_congr rfl fun g _ => ?_))
  rw [natCard_fixed_chains ε R hε]
  by_cases h : ε g = 1 <;> simp [fixProper, fixCount, profile, mem_properSub, h]

variable (hs : Function.Surjective ε)
include hs

/-- **Achiral orbits from the profile**. -/
theorem achiral_of_profile :
    Nat.card S.G * numAch ε R n =
      2 * (((Finset.univ : Finset S.G).val.map (profile ε R)).map (fixImproper n)).sum := by
  rw [← sum_improper R n hε]
  exact card_mul_numAchiral _ (index_properSub ε hs)

/-- **Chiral orbits from the profile**. -/
theorem chiral_of_profile :
    Nat.card S.G * numCh ε R n +
        (((Finset.univ : Finset S.G).val.map (profile ε R)).map (fixImproper n)).sum =
      (((Finset.univ : Finset S.G).val.map (profile ε R)).map (fixProper n)).sum := by
  rw [← sum_improper R n hε, ← sum_proper R n hε]
  exact card_mul_numChiral _ (index_properSub ε hs)

omit hε [DecidableEq S.A] [DecidablePred (· ∈ R)] in
/-- Every orbit is achiral or chiral. -/
theorem achiral_add_chiral :
    numAch ε R n + numCh ε R n = Nat.card (Quotient (MulAction.orbitRel S.G (R.chains n))) :=
  numAchiral_add_numChiral _ (index_properSub ε hs)

end ColumnarSpec

/-! ## Product case: `G = P × ℤ/2`, `ε = snd` -/

namespace FlipSpec

variable (F : FlipSpec)

/-- The proper symmetries `G⁺ = P × {e}`: those keeping the layer order. -/
def properSub : Subgroup F.G := (MonoidHom.snd F.toSpec.P F.toSpec.K).ker

lemma mem_properSub {g : F.G} : g ∈ F.properSub ↔ g.2 = 1 := MonoidHom.mem_ker

instance : DecidablePred (· ∈ F.properSub) := fun g =>
  decidable_of_iff (g.2 = 1) F.mem_properSub.symm

/-- `G⁺` has index 2. -/
lemma index_properSub : F.properSub.index = 2 := by
  rw [properSub, Subgroup.index_ker, MonoidHom.range_eq_top.2 Prod.snd_surjective,
    Subgroup.card_top]
  change Nat.card (Multiplicative (ZMod 2)) = 2
  rw [Nat.card_eq_fintype_card]
  rfl

variable [Fintype F.A] [DecidableEq F.A] (R : RowSystem F.toSpec) [DecidablePred (· ∈ R)]
  (n : ℕ)

/-- The number of achiral orbits of the valid `n`-layer chains. -/
noncomputable abbrev numAch : ℕ :=
  numAchiral (X := R.chains n) F.properSub (Subgroup.normal_of_index_eq_two F.index_properSub)

/-- The number of chiral orbits (enantiomeric pairs). -/
noncomputable abbrev numCh : ℕ :=
  numChiral (X := R.chains n) F.properSub (Subgroup.normal_of_index_eq_two F.index_properSub)

variable [Fintype F.P]

lemma sum_improper :
    ∑ g ∈ Finset.univ.filter (· ∉ F.properSub), Nat.card {x : R.chains n // g • x = x} =
      (((Finset.univ : Finset F.G).val.map (F.profile R)).map (fixImproper n)).sum := by
  rw [Multiset.map_map, Finset.sum_filter]
  refine (Finset.sum_eq_multiset_sum _ _).trans (congrArg _ (Multiset.map_congr rfl fun g _ => ?_))
  rw [F.natCard_fixed_chains R n g]
  by_cases h : g.2 = 1 <;> simp [fixImproper, fixCount, profile, mem_properSub, h]

lemma sum_proper :
    ∑ g ∈ Finset.univ.filter (· ∈ F.properSub), Nat.card {x : R.chains n // g • x = x} =
      (((Finset.univ : Finset F.G).val.map (F.profile R)).map (fixProper n)).sum := by
  rw [Multiset.map_map, Finset.sum_filter]
  refine (Finset.sum_eq_multiset_sum _ _).trans (congrArg _ (Multiset.map_congr rfl fun g _ => ?_))
  rw [F.natCard_fixed_chains R n g]
  by_cases h : g.2 = 1 <;> simp [fixProper, fixCount, profile, mem_properSub, h]

/-- **Achiral orbits from the profile**. -/
theorem achiral_of_profile :
    2 * Nat.card F.P * F.numAch R n =
      2 * (((Finset.univ : Finset F.G).val.map (F.profile R)).map (fixImproper n)).sum := by
  rw [← F.sum_improper R n, ← F.card_G]
  exact card_mul_numAchiral _ F.index_properSub

/-- **Chiral orbits from the profile**. -/
theorem chiral_of_profile :
    2 * Nat.card F.P * F.numCh R n +
        (((Finset.univ : Finset F.G).val.map (F.profile R)).map (fixImproper n)).sum =
      (((Finset.univ : Finset F.G).val.map (F.profile R)).map (fixProper n)).sum := by
  rw [← F.sum_improper R n, ← F.sum_proper R n, ← F.card_G]
  exact card_mul_numChiral _ F.index_properSub

omit [DecidableEq F.A] [DecidablePred (· ∈ R)] in
/-- Every orbit is achiral or chiral. -/
theorem achiral_add_chiral :
    F.numAch R n + F.numCh R n = Nat.card (Quotient (MulAction.orbitRel F.G (R.chains n))) :=
  numAchiral_add_numChiral _ F.index_properSub

end FlipSpec

end Strata.Framework
