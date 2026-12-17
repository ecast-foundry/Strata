module

public import Strata.Framework.KindsSubstrate
public import Strata.Instances.PbO.Heterostacks
public import Strata.Instances.PbO.LayerGroup
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Heterostacks on an FeSe substrate, by composition

Stacks of PbO-type layers on an FeSe-type substrate, counted by
composition (`Framework/KindsSubstrate.lean`, ADR-0018 phase 4): a pair
(substrate position, stack) up to a group, `|H| · N_n = Σ_h s(h) · kterm`.
Two models of the substrate:

1. **A substrate that can be turned over** (a monolayer; equivalently,
   registries distinguished: `Substrate.lean`), the full group of the
   scaffold (order 64). FeSe / FeTe layers, variables `X₀` (FeSe), `X₁`
   (FeTe), `p₁ = X₀ + X₁`, `p₂ = X₀² + X₁²`; for every `n`
   (`subFeTePoly`):

   `4 · N_n = (4p₁)ⁿ + (2p₁)ⁿ + c_n (4p₂)^⌊n/2⌋`,  `c_n = 2` (even), `6p₁` (odd).

   `N₁ = 3p₁`, `P₂ = 5p₁² + 2p₂` (`subFeTePoly_one`, `_two`); with no FeTe
   layer, 3 and 7: the FeSe counts of 2 and 3 layers, the shift of
   `orbits_fese_layer_eq_succ`.
2. **A bulk substrate**, which cannot be turned over: the elements that
   keep `z` (`polar`, order 32). Then the polarity of a Janus layer is
   seen: FeSe, FeTe, Janus with Se up (`janusRow`) and with Te up
   (`janusDownRow`) are four kinds, and for every `n` (`bulkPoly`)

   `2 · N_n = (4p₁)ⁿ + (2p₁)ⁿ`,  `p₁ = X₀ + X₁ + X₂ + X₃`:

   no element turns the stack over, so every composition is counted by
   the same factor: `N_n = 2^(n−1) (2ⁿ + 1) p₁ⁿ`, e.g. `N₁ = 3p₁`,
   `P₂ = 10p₁²` (`bulkPoly_one`, `bulkPoly_two`).

The profiles are computed on explicit lists of the orbits
(`profileKinds_eq_list`, `orbitFix_eq_list`).

## References

- [ADR-0018](../../../docs/adr/0018-polya-de-bruijn-bridge.md),
  [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.PbO

open Strata.Framework Strata.Framework.ColumnarSpec Strata.Alphabets MvPolynomial

/-! ## A substrate that can be turned over -/

/-- FeSe and FeTe. -/
def feTeKinds : Fin 2 → (vSpec (Fin 3)).Row := ![feseRow, feteRow]

/-- Their orbits, listed. -/
def feTeLists : Fin 2 → List (vSpec (Fin 3)).Row := ![feseList, feteList]

lemma feTe_distinct : Distinct feTeKinds := by
  unfold Distinct
  decide +kernel

lemma feTeLists_nodup : ∀ i, (feTeLists i).Nodup := by decide +kernel
lemma feTeLists_mem : ∀ i (x : (vSpec (Fin 3)).G), x • feTeKinds i ∈ feTeLists i := by
  decide +kernel
lemma feTeLists_card : ∀ i, orbitFix (feTeKinds i) 1 = (feTeLists i).length := by
  decide +kernel
lemma feTeLists_reach : ∀ i, ∀ w ∈ feTeLists i, ∃ x : (vSpec (Fin 3)).G, x • feTeKinds i = w :=
  fun i => reach_of_card _ _ (feTeLists_nodup i) (feTeLists_mem i) (feTeLists_card i)

/-- The profile with the substrate count: the substrate fixes the same
positions as an FeSe layer. -/
def profileSubFeTe : Multiset (ℕ × Bool × (Fin 2 → ℕ) × (Fin 2 → ℕ)) :=
  Multiset.replicate 8 (0, true, fun _ => 0, fun _ => 0) +
  Multiset.replicate 12 (0, true, fun _ => 0, fun _ => 4) +
  Multiset.replicate 8 (0, false, fun _ => 0, fun _ => 0) +
  Multiset.replicate 12 (0, false, fun _ => 0, fun _ => 4) +
  Multiset.replicate 8 (2, true, fun _ => 2, fun _ => 4) +
  Multiset.replicate 8 (2, false, fun _ => 2, fun _ => 4) +
  Multiset.replicate 4 (4, true, fun _ => 4, fun _ => 4) +
  Multiset.replicate 4 (4, false, fun _ => 4, fun _ => 4)

theorem profile_subFeTe :
    (Finset.univ : Finset (vSpec (Fin 3)).G).val.map
        (fun g => (orbitFix feseRow g, profileKinds feTeKinds eps g)) = profileSubFeTe := by
  have e : (fun g => (orbitFix feseRow g, profileKinds feTeKinds eps g)) =
      fun g => ((feseList.filter fun w => decide (g • w = w)).length,
        profileKindsL eps feTeLists g) := by
    funext g
    rw [profileKinds_eq_list feTeKinds eps feTeLists feTeLists_nodup feTeLists_mem feTeLists_reach,
      orbitFix_eq_list feseRow feseList feseList_nodup fese_mem fese_reach]
  rw [e]
  decide +kernel

variable (n : ℕ)

/-- The generating polynomial of FeSe/FeTe stacks on a substrate that can be
turned over. -/
noncomputable abbrev subFeTeGen : MvPolynomial (Fin 2) ℕ := subGen feseRow n feTe_distinct

lemma card_vG2 : (Fintype.card (vSpec (Fin 3)).G : MvPolynomial (Fin 2) ℕ) = 64 := by
  exact_mod_cast card_G

lemma sixteen_ne_zero2 : (16 : MvPolynomial (Fin 2) ℕ) ≠ 0 := by
  intro h
  have := congrArg (fun p : MvPolynomial (Fin 2) ℕ => p.coeff 0) h
  simp at this

/-- **FeSe/FeTe on a substrate that can be turned over**, every `n`. -/
theorem subFeTePoly :
    (4 : MvPolynomial (Fin 2) ℕ) * subFeTeGen n =
      (4 * ∑ i, X i) ^ n + (2 * ∑ i, X i) ^ n +
        (if n % 2 = 0 then 2 else 6 * ∑ i, X i) * (4 * ∑ i, X i ^ 2) ^ (n / 2) := by
  have h := card_mul_subGen_eq feseRow n feTe_distinct (pboSpec_isFlip _ _ _) profile_subFeTe
  rw [card_vG2] at h
  apply mul_left_cancel₀ sixteen_ne_zero2
  rw [← mul_assoc, show (16 : MvPolynomial (Fin 2) ℕ) * 4 = 64 by norm_num, subFeTeGen, h]
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · simp [profileSubFeTe, kterm, hp]
    ring
  · simp [profileSubFeTe, kterm, hp]
    ring

lemma four_ne_zero2 : (4 : MvPolynomial (Fin 2) ℕ) ≠ 0 := by
  intro h
  have := congrArg (fun p : MvPolynomial (Fin 2) ℕ => p.coeff 0) h
  simp at this

/-- One layer on the substrate: 3 positions for each kind. -/
theorem subFeTePoly_one : subFeTeGen 1 = 3 * ∑ i, X i := by
  apply mul_left_cancel₀ four_ne_zero2
  rw [subFeTePoly 1]
  norm_num
  ring

/-- Two layers: `5p₁² + 2p₂`; with FeSe only, `5 + 2 = 7`, the FeSe count
of three layers. -/
theorem subFeTePoly_two : subFeTeGen 2 = 5 * (∑ i, X i) ^ 2 + 2 * ∑ i, X i ^ 2 := by
  apply mul_left_cancel₀ four_ne_zero2
  rw [subFeTePoly 2]
  norm_num
  ring

/-! ## A bulk substrate: the elements that keep `z` -/

/-- The elements of the scaffold group that keep `z`. -/
abbrev polar : Subgroup (vSpec (Fin 3)).G := (eps : (vSpec (Fin 3)).G →* _).ker

instance : DecidablePred (· ∈ polar) := fun g =>
  inferInstanceAs (Decidable (eps g = 1))

instance : Fintype ((vSpec (Fin 3)).restrict polar).G := inferInstanceAs (Fintype polar)

/-- The scaffold restricted to `polar`. -/
abbrev bulkSpec : ColumnarSpec := (vSpec (Fin 3)).restrict polar

lemma card_polar : Fintype.card bulkSpec.G = 32 := by decide +kernel

/-- Janus with Te up and Se down. -/
def janusDownRow : (vSpec (Fin 3)).Row := ![fe, teUp, fe, seDown]

/-- FeSe, FeTe, Janus (Se up), Janus (Te up). -/
def bulkKinds : Fin 4 → bulkSpec.Row := ![feseRow, feteRow, janusRow, janusDownRow]

/-- Their orbits under `polar`, listed. -/
def bulkLists : Fin 4 → List bulkSpec.Row :=
  ![feseList, feteList, janusList.take 4, janusList.drop 4]

lemma bulk_distinct : Distinct bulkKinds := by
  unfold Distinct
  decide +kernel

lemma bulkLists_nodup : ∀ i, (bulkLists i).Nodup := by decide +kernel
lemma bulkLists_mem : ∀ i (x : bulkSpec.G), x • bulkKinds i ∈ bulkLists i := by
  decide +kernel
lemma bulkLists_card : ∀ i, orbitFix (bulkKinds i) 1 = (bulkLists i).length := by
  decide +kernel
lemma bulkLists_reach : ∀ i, ∀ w ∈ bulkLists i, ∃ x : bulkSpec.G, x • bulkKinds i = w :=
  fun i => reach_of_card _ _ (bulkLists_nodup i) (bulkLists_mem i) (bulkLists_card i)

/-- `bulkSpec` is a flip spec in which nothing turns the stack over. -/
lemma bulk_isFlip : bulkSpec.IsFlip (eps.comp polar.subtype) :=
  (pboSpec_isFlip _ _ _).restrict polar

/-- The profile on a bulk substrate: nothing turns the stack over. -/
def profileBulk : Multiset (ℕ × Bool × (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  Multiset.replicate 8 (0, true, fun _ => 0, fun _ => 0) +
  Multiset.replicate 12 (0, true, fun _ => 0, fun _ => 4) +
  Multiset.replicate 8 (2, true, fun _ => 2, fun _ => 4) +
  Multiset.replicate 4 (4, true, fun _ => 4, fun _ => 4)

theorem profile_bulk :
    (Finset.univ : Finset bulkSpec.G).val.map
        (fun g => (orbitFix (S := bulkSpec) feseRow g,
          profileKinds bulkKinds (eps.comp polar.subtype) g)) = profileBulk := by
  have e : (fun g => (orbitFix (S := bulkSpec) feseRow g,
        profileKinds bulkKinds (eps.comp polar.subtype) g)) =
      fun g => (((bulkLists 0).filter fun w => decide (g • w = w)).length,
        profileKindsL (eps.comp polar.subtype) bulkLists g) := by
    funext g
    rw [profileKinds_eq_list bulkKinds (eps.comp polar.subtype) bulkLists bulkLists_nodup bulkLists_mem bulkLists_reach,
      orbitFix_eq_list (S := bulkSpec) feseRow (bulkLists 0) (bulkLists_nodup 0)
        (bulkLists_mem 0) (bulkLists_reach 0)]
  rw [e]
  decide +kernel

/-- The generating polynomial of the stacks on a bulk FeSe substrate. -/
noncomputable abbrev bulkGen : MvPolynomial (Fin 4) ℕ :=
  subGen (S := bulkSpec) feseRow n bulk_distinct

lemma sixteen_ne_zero4 : (16 : MvPolynomial (Fin 4) ℕ) ≠ 0 := by
  intro h
  have := congrArg (fun p : MvPolynomial (Fin 4) ℕ => p.coeff 0) h
  simp at this

/-- **Stacks on a bulk FeSe substrate**, every `n`: every composition counts
alike. -/
theorem bulkPoly :
    (2 : MvPolynomial (Fin 4) ℕ) * bulkGen n = (4 * ∑ i, X i) ^ n + (2 * ∑ i, X i) ^ n := by
  have h := card_mul_subGen_eq (S := bulkSpec) feseRow n bulk_distinct bulk_isFlip profile_bulk
  rw [show (Fintype.card bulkSpec.G : MvPolynomial (Fin 4) ℕ) = 32 by
    exact_mod_cast card_polar] at h
  apply mul_left_cancel₀ sixteen_ne_zero4
  rw [← mul_assoc, show (16 : MvPolynomial (Fin 4) ℕ) * 2 = 32 by norm_num, bulkGen, h]
  simp [profileBulk, kterm, ← Finset.mul_sum]
  ring

lemma two_ne_zero4 : (2 : MvPolynomial (Fin 4) ℕ) ≠ 0 := by
  intro h
  have := congrArg (fun p : MvPolynomial (Fin 4) ℕ => p.coeff 0) h
  simp at this

/-- One layer on a bulk substrate: 3 positions for each of the four kinds. -/
theorem bulkPoly_one : bulkGen 1 = 3 * ∑ i, X i := by
  apply mul_left_cancel₀ two_ne_zero4
  rw [bulkPoly 1]
  ring

/-- Two layers on a bulk substrate: `10p₁²`. -/
theorem bulkPoly_two : bulkGen 2 = 10 * (∑ i, X i) ^ 2 := by
  apply mul_left_cancel₀ two_ne_zero4
  rw [bulkPoly 2]
  ring

end Strata.Instances.PbO
