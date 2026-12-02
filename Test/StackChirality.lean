module

public import Test.StackOptions
public import Strata.Alphabets.Chirality

/-!
# Test: chiral and achiral periodic stacks

A periodic stack is **achiral** if turning it over (some reflection of the
period) gives back the same stack, up to the symmetries of the option; the
others come in **chiral** pairs. This is the chiral/achiral split of the
framework (`Alphabets/Chirality.lean`, Burnside twisted by the sign) for the
subgroup of rotations, of index 2 in `D_k`.

For the non-polar option `F` and the Hägg type `X`:

* `k · a_F(k) = Σ_i |Fix(sr i)|` (`flips_achiral`);
* `k · a_X(k) = [k even] (k/2) 2^(k/2)` (`haggs_achiral`);
* **for odd `k` every Hägg-type stack is chiral** (`haggs_achiral_odd`):
  turning it over swaps every choice, and the middle layer of a reflection
  would have to be its own swap. This is the periodic analogue of "BBU with an
  odd number of layers has no achiral configuration" in JAM.

## Main results

- `card_mul_numAchiral_stack`: the achiral count from the reflections, for
  any option whose rotations do not swap.
- **`flips_achiral`**, **`haggs_achiral`**, **`haggs_achiral_odd`**,
  **`haggs_chiral_odd`**.
-/

@[expose] public section

namespace Strata.Test.Necklaces

open Strata Strata.Framework Strata.Alphabets Function DihedralGroup MulAction

section Chirality

variable (n : ℕ) (κ : DihedralGroup (n + 1) →* Multiplicative (ZMod 2))

/-- The parity of a symmetry: `1` on rotations, `v` on reflections. -/
def parG : (stackSpec n _ (MonoidHom.id (DihedralGroup (n + 1))) κ).P ×
    (stackSpec n _ (MonoidHom.id (DihedralGroup (n + 1))) κ).K →* Multiplicative (ZMod 2) where
  toFun g := dihParity (n + 1) g.2
  map_one' := map_one (dihParity (n + 1))
  map_mul' a b := map_mul (dihParity (n + 1)) a.2 b.2

/-- The rotations of the period, a subgroup of index 2. -/
def rotSub : Subgroup ((stackSpec n _ (MonoidHom.id (DihedralGroup (n + 1))) κ).P ×
    (stackSpec n _ (MonoidHom.id (DihedralGroup (n + 1))) κ).K) :=
  (parG n κ).ker

lemma rotSub_index : (rotSub n κ).index = 2 := by
  refine (Subgroup.index_ker _).trans ?_
  rw [MonoidHom.range_eq_top.2, Subgroup.card_top, Nat.card_eq_fintype_card]
  · rfl
  · intro y
    rcases Z2.eq_one_or_eq_v y with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨(1, sr 0), rfl⟩

lemma mem_rotSub_r (p : (stackSpec n _ (MonoidHom.id (DihedralGroup (n + 1))) κ).P)
    (a : ZMod (n + 1)) :
    ((p, r a) : (stackSpec n _ (MonoidHom.id _) κ).P × (stackSpec n _ (MonoidHom.id _) κ).K) ∈
      rotSub n κ := rfl

lemma not_mem_rotSub_sr (p : (stackSpec n _ (MonoidHom.id (DihedralGroup (n + 1))) κ).P)
    (i : ZMod (n + 1)) :
    ((p, sr i) : (stackSpec n _ (MonoidHom.id _) κ).P × (stackSpec n _ (MonoidHom.id _) κ).K) ∉
      rotSub n κ := by
  show ¬ (Z2.v = 1)
  decide

open Classical in
/-- **Achiral stacks from the reflections**: `2k · a = 2 Σ_i |Fix(sr i)|`. -/
theorem card_mul_numAchiral_stack :
    2 * (n + 1) * numAchiral (X := (stackRows n _ (MonoidHom.id _) κ).chains (n + 1))
        (rotSub n κ) (Subgroup.normal_of_index_eq_two (rotSub_index n κ)) =
      2 * ∑ i : ZMod (n + 1), Nat.card {c : (stackSpec n _ (MonoidHom.id _) κ).Chain (n + 1) //
        c ∈ (stackRows n (DihedralGroup (n + 1)) (MonoidHom.id _) κ).chains (n + 1) ∧
          (((1 : (stackSpec n _ (MonoidHom.id _) κ).P), sr i) :
            (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) κ).P ×
              (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) κ).K) • c = c} := by
  have h := card_mul_numAchiral (X := (stackRows n _ (MonoidHom.id _) κ).chains (n + 1))
    (rotSub n κ) (rotSub_index n κ)
  have hG : Nat.card ((stackSpec n _ (MonoidHom.id (DihedralGroup (n + 1))) κ).P ×
      (stackSpec n _ (MonoidHom.id (DihedralGroup (n + 1))) κ).K) = 2 * (n + 1) := by
    rw [Nat.card_prod, show Nat.card (stackSpec n _ (MonoidHom.id (DihedralGroup (n + 1))) κ).P = 1
      from Nat.card_unique, one_mul]
    exact DihedralGroup.nat_card
  rw [hG] at h
  rw [h, Finset.sum_filter, Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ (1 : (stackSpec n _ (MonoidHom.id _) κ).P)]
  congr 1
  erw [sum_dihedral]
  simp only [mem_rotSub_r, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, zero_add,
    not_mem_rotSub_sr, not_false_eq_true]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ProductSpec.natCard_fixed_subtype _ _

/-- **Achiral non-polar stacks**: `k · a_F(k) = Σ_i |Fix(sr i)|`. -/
theorem flips_achiral :
    (n + 1) * numAchiral (X := (stackRows n _ (MonoidHom.id _) 1).chains (n + 1))
        (rotSub n 1) (Subgroup.normal_of_index_eq_two (rotSub_index n 1)) =
      if Even (n + 1) then (n + 1) / 2 * (2 ^ ((n + 1) / 2 + 1) + 2 ^ ((n + 1) / 2))
      else (n + 1) * 2 ^ ((n + 1) / 2 + 1) := by
  have h := card_mul_numAchiral_stack n 1
  rw [flips_refl_sum, mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h

/-- **Achiral Hägg-type stacks**: `k · a_X(k) = [k even] (k/2) 2^(k/2)`. -/
theorem haggs_achiral :
    (n + 1) * numAchiral (X := (stackRows n _ (MonoidHom.id _) (dihParity (n + 1))).chains (n + 1))
        (rotSub n (dihParity (n + 1)))
        (Subgroup.normal_of_index_eq_two (rotSub_index n (dihParity (n + 1)))) =
      if Even (n + 1) then (n + 1) / 2 * 2 ^ ((n + 1) / 2) else 0 := by
  have h := card_mul_numAchiral_stack n (dihParity (n + 1))
  rw [haggs_refl_sum, mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h

/-- **For odd `k`, every Hägg-type stack is chiral.** -/
theorem haggs_achiral_odd (ho : Odd (n + 1)) :
    numAchiral (X := (stackRows n _ (MonoidHom.id _) (dihParity (n + 1))).chains (n + 1))
        (rotSub n (dihParity (n + 1)))
        (Subgroup.normal_of_index_eq_two (rotSub_index n (dihParity (n + 1)))) = 0 := by
  have h := haggs_achiral n
  simp only [Nat.not_even_iff_odd.2 ho, ↓reduceIte] at h
  exact (Nat.mul_eq_zero.1 h).resolve_left (Nat.succ_ne_zero n)

/-- **For odd `k`, the Hägg-type stacks come in enantiomeric pairs**: the
number of chiral pairs is the number of orbits. -/
theorem haggs_chiral_odd (ho : Odd (n + 1)) :
    numChiral (X := (stackRows n _ (MonoidHom.id _) (dihParity (n + 1))).chains (n + 1))
        (rotSub n (dihParity (n + 1)))
        (Subgroup.normal_of_index_eq_two (rotSub_index n (dihParity (n + 1)))) = haggs n := by
  have h := numAchiral_add_numChiral (X := (stackRows n _ (MonoidHom.id _)
    (dihParity (n + 1))).chains (n + 1)) (rotSub n (dihParity (n + 1)))
    (rotSub_index n (dihParity (n + 1)))
  rw [haggs_achiral_odd n ho, zero_add] at h
  exact h

end Chirality

/-- info: 'Strata.Test.Necklaces.haggs_achiral_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms haggs_achiral_odd

end Strata.Test.Necklaces
