module

public import Strata.Instances.PbO.Heterostacks
public import Strata.Instances.PbO.Lateral
public import Strata.Instances.Square.Chirality

/-!
# Chiral and achiral stacks of FeSe-type, Janus and displaced layers

The proper symmetries of the PbO-type cell are `G⁺ = ker eps`
(`ColumnarSpec.properSub`): the elements that keep the layer order,
whatever they do to the sites. The count of achiral orbits is read off the
improper half of the profile (`ColumnarSpec.achiral_of_profile`).

## Main results

- `achiral_fese`, `achiral_fete`, `achiral_janus`: closed forms of `16 · a`
  for every `n ≥ 2`.
- **`achiral_fese_eq_adjP`**: FeSe-type stacks have the chiral/achiral
  split of the adjacent-planar option of the square cell, as they have its
  orbit count (`orbits_fese`).
- **`achiral_janus_odd`**: every Janus stack with an odd number of layers
  is chiral.
- `achiral_polar`, `achiral_antipolar`: closed forms of `64 · a` for the
  layers with Fe displaced in the plane (`Lateral.lean`); the two split
  alike, as they count alike (same profile).

## References

-/

@[expose] public section

namespace Strata.Instances.PbO

open Strata.Framework

lemma eps_surjective : Function.Surjective eps := fun t => ⟨(1, t), rfl⟩

variable (n : ℕ) (hn : 2 ≤ n)
include hn

private lemma zph : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)

lemma sum_improper_fese : (profileFeSe.map (fixImproper n)).sum =
    4 * (4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
      2 * (4 ^ (n / 2) * 2 ^ (n % 2))) := by
  simp only [profileFeSe, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, fixImproper, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul, zph n hn, zero_mul]
  omega

lemma sum_improper_janus : (profileJanus.map (fixImproper n)).sum =
    24 * (8 ^ (n / 2) * 0 ^ (n % 2)) := by
  simp only [profileJanus, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, fixImproper, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul, zph n hn, zero_mul]
  omega

lemma sum_improper_polar : (profilePolar.map (fixImproper n)).sum =
    16 ^ (n / 2) * 16 ^ (n % 2) + 2 * (16 ^ (n / 2) * 8 ^ (n % 2)) +
      17 * (16 ^ (n / 2) * 0 ^ (n % 2)) := by
  simp only [profilePolar, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, fixImproper, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul, zph n hn, zero_mul]
  omega

/-- **FeSe-type stacks.** -/
theorem achiral_fese :
    16 * ColumnarSpec.numAch eps feseRows n =
      2 * (4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2))) := by
  have h := ColumnarSpec.achiral_of_profile feseRows n (pboSpec_isFlip _ _ _) eps_surjective
  rw [natCard_vSpec_G, profile_fese, sum_improper_fese n hn] at h
  omega

/-- **FeTe stacks**: the profile of FeSe (`profile_fete`). -/
theorem achiral_fete :
    16 * ColumnarSpec.numAch eps feteRows n =
      2 * (4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2))) := by
  have h := ColumnarSpec.achiral_of_profile feteRows n (pboSpec_isFlip _ _ _) eps_surjective
  rw [natCard_vSpec_G, profile_fete, sum_improper_fese n hn] at h
  omega

/-- **Janus stacks.** -/
theorem achiral_janus :
    16 * ColumnarSpec.numAch eps janusRows n = 12 * (8 ^ (n / 2) * 0 ^ (n % 2)) := by
  have h := ColumnarSpec.achiral_of_profile janusRows n (pboSpec_isFlip _ _ _) eps_surjective
  rw [natCard_vSpec_G, profile_janus, sum_improper_janus n hn] at h
  omega

/-- **Stacks of polar layers** (both Fe displaced along `+x`). -/
theorem achiral_polar :
    64 * ColumnarSpec.numAch eps polarRows n =
      2 * (16 ^ (n / 2) * 16 ^ (n % 2) + 2 * (16 ^ (n / 2) * 8 ^ (n % 2)) +
        17 * (16 ^ (n / 2) * 0 ^ (n % 2))) := by
  have h := ColumnarSpec.achiral_of_profile polarRows n (pboSpec_isFlip _ _ _) eps_surjective
  rw [natCard_lSpec_G, profile_polar, sum_improper_polar n hn] at h
  omega

/-- **Stacks of antipolar layers**: the split of the polar ones. -/
theorem achiral_antipolar :
    64 * ColumnarSpec.numAch eps antipolarRows n =
      2 * (16 ^ (n / 2) * 16 ^ (n % 2) + 2 * (16 ^ (n / 2) * 8 ^ (n % 2)) +
        17 * (16 ^ (n / 2) * 0 ^ (n % 2))) := by
  have h := ColumnarSpec.achiral_of_profile antipolarRows n (pboSpec_isFlip _ _ _) eps_surjective
  rw [natCard_lSpec_G, profile_antipolar, sum_improper_polar n hn] at h
  omega

/-- **FeSe-type stacks split as the adjacent-planar square option.** -/
theorem achiral_fese_eq_adjP :
    ColumnarSpec.numAch eps feseRows n = ColumnarSpec.numAch (Square.sqPlanar Unit).eps Square.adjP n :=
  Nat.eq_of_mul_eq_mul_left (by norm_num) ((achiral_fese n hn).trans (Square.achiral_adjP n hn).symm)

/-- **Every Janus stack with an odd number of layers is chiral.** -/
theorem achiral_janus_odd (hodd : n % 2 = 1) : ColumnarSpec.numAch eps janusRows n = 0 := by
  have h := achiral_janus n hn
  rw [hodd] at h
  simpa using h

end Strata.Instances.PbO
