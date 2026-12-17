module

public import Strata.Alphabets.FlipChirality
public import Strata.Instances.JAM.Dichotomy
public import Strata.Burnside.SubgroupClasses

/-!
# Chiral and achiral JAM configurations

The sign map of JAM is the projection onto `K = ℤ/2`: the proper
symmetries `G⁺ = S₃ × {e}` keep the stacking order, the improper ones
(`t = v`) reverse it (and, for buckled options, flip the signs). A stacking
is **achiral** if some improper symmetry fixes it, **chiral** otherwise;
chiral stackings come in enantiomeric pairs.

By `Alphabets/Chirality.lean` and the cycle count, the number `a` of
achiral orbits is read off the improper part of the profile:

  `12 · a = 2 · Σ_{t = v} b^(n/2) · a^(n%2)`.

## Main results

- `achiral_jam`, `chiral_jam`: the split, for any JAM option, in terms of
  the profile (`Alphabets/FlipChirality.lean` with `|G| = 12`).
- `achiral_PL`, `achiral_BPL`, `achiral_BU`, `achiral_BBU`: explicit
  formulas.
- **`achiral_BPL_eq_BU`**, **`chiral_BPL_eq_BU`**: BPL and BU have the same
  chiral/achiral split for every `n ≥ 2`, so
  the sign-twisted count does not detect their non-isomorphism for odd `n`.
- **`achiral_BBU_odd`**: every BBU stacking with an odd number of layers is
  chiral.
- **`sphericity`**: of the ten subgroup classes,
  `U₂, U₄, U₆, U₈, U₉, U₁₀` are homospheric (they contain an improper
  element: their orbits are achiral) and `U₁, U₃, U₅, U₇` are
  enantiospheric (contained in `G⁺ = U₇`: their orbits are chiral pairs).

The full USCI-CF monomial also needs the number of orbits of each type
`G/Uᵢ`, which the marks determine (the Marks Lemma); its closed form for every
`n` is in `Instances/JAM/OrbitTypes.lean`.

## References

-/

@[expose] public section

namespace Strata.Instances.JAM

open Strata Strata.Framework Strata.Alphabets
open Strata.Framework.ColumnarSpec

/-! ## The split in terms of profiles -/

variable {Atom : Type} {o : OptionType} [Fintype Atom] [DecidableEq Atom]
  (R : RowSystem (jamSpec Atom o)) [DecidablePred (· ∈ R)] (n : ℕ)

/-- **Achiral orbits from the profile**, with `|G| = 12`. -/
theorem achiral_jam :
    12 * numAch eps R n =
      2 * (((Finset.univ : Finset (Gs Atom o)).val.map (profile eps R)).map (fixImproper n)).sum := by
  rw [← card_Gs (Atom := Atom) (o := o)]
  exact achiral_of_profile (S := (jamSpec Atom o).toSpec) R n jamSpec_isFlip eps_surjective

/-- **Chiral orbits from the profile**, with `|G| = 12`. -/
theorem chiral_jam :
    12 * numCh eps R n +
        (((Finset.univ : Finset (Gs Atom o)).val.map (profile eps R)).map (fixImproper n)).sum =
      (((Finset.univ : Finset (Gs Atom o)).val.map (profile eps R)).map (fixProper n)).sum := by
  rw [← card_Gs (Atom := Atom) (o := o)]
  exact chiral_of_profile (S := (jamSpec Atom o).toSpec) R n jamSpec_isFlip eps_surjective

end Strata.Instances.JAM

/-! ## The four binary options -/

namespace Strata.Instances.JAM

open Strata Strata.Framework Strata.Alphabets
open Strata.Framework.ColumnarSpec

variable (n : ℕ)

theorem achiral_PL (hn : 2 ≤ n) :
    12 * numAch eps plRows n = 2 * (3 ^ (n / 2) * 3 ^ (n % 2) + 3 * 3 ^ (n / 2)) := by
  rw [achiral_jam, profile_PL]
  have h0 : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)
  simp [fixImproper, h0]
  ring

theorem achiral_BPL (hn : 2 ≤ n) :
    12 * numAch eps bplRows n = 2 * (6 ^ (n / 2) * 6 ^ (n % 2) + 3 * (6 ^ (n / 2) * 0 ^ (n % 2))) := by
  rw [achiral_jam, profile_BPL]
  have h0 : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)
  simp [fixImproper, h0]
  ring

theorem achiral_BU (hn : 2 ≤ n) :
    12 * numAch eps buRows n = 2 * (6 ^ (n / 2) * 0 ^ (n % 2) + 3 * (6 ^ (n / 2) * 2 ^ (n % 2))) := by
  rw [achiral_jam, profile_BU]
  have h0 : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)
  simp [fixImproper, h0]
  ring

theorem achiral_BBU (hn : 2 ≤ n) :
    12 * numAch eps bbuRows n = 2 * (4 * (12 ^ (n / 2) * 0 ^ (n % 2))) := by
  rw [achiral_jam, profile_BBU]
  have h0 : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)
  simp [fixImproper, h0]
  ring

/-- **BPL and BU have the same number of achiral orbits** for every `n ≥ 2`. -/
theorem achiral_BPL_eq_BU (hn : 2 ≤ n) : numAch eps bplRows n = numAch eps buRows n := by
  have h1 := achiral_BPL n hn
  have h2 := achiral_BU n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] at h1 h2 <;> simp at h1 h2 <;> omega

/-- **BPL and BU have the same chiral/achiral split** for every `n ≥ 2`: the sign-twisted count does not see that the
two are non-isomorphic `G`-sets for odd `n` (the BPL/BU Dichotomy). -/
theorem chiral_BPL_eq_BU (hn : 2 ≤ n) : numCh eps bplRows n = numCh eps buRows n := by
  have h1 : numAch eps bplRows n + numCh eps bplRows n =
      Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .planar) (bplRows.chains n))) :=
    achiral_add_chiral bplRows n eps_surjective
  have h2 : numAch eps buRows n + numCh eps buRows n =
      Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (buRows.chains n))) :=
    achiral_add_chiral buRows n eps_surjective
  have h3 := card_orbits_BPL_eq_BU n hn
  have h4 := achiral_BPL_eq_BU n hn
  omega

/-- **Every BBU stacking with an odd number of layers is chiral.** -/
theorem achiral_BBU_odd (hn : 2 ≤ n) (hodd : n % 2 = 1) : numAch eps bbuRows n = 0 := by
  have h := achiral_BBU n hn
  rw [hodd] at h
  simpa using h

/-! ## Sphericity of the ten subgroup classes (USCI-CF) -/

open Strata.Burnside in
/-- **Sphericity**: a subgroup class is homospheric
(its orbits are achiral) iff it contains an improper element (`t = v`),
and enantiospheric (its orbits come in chiral pairs) iff it lies in
`G⁺ = S₃ × {e} = U₇`. -/
theorem sphericity :
    (∀ g ∈ U1, g.2 = 1) ∧ (∃ g ∈ U2, g.2 ≠ 1) ∧ (∀ g ∈ U3, g.2 = 1) ∧ (∃ g ∈ U4, g.2 ≠ 1) ∧
    (∀ g ∈ U5, g.2 = 1) ∧ (∃ g ∈ U6, g.2 ≠ 1) ∧ (∀ g ∈ U7, g.2 = 1) ∧ (∃ g ∈ U8, g.2 ≠ 1) ∧
    (∃ g ∈ U9, g.2 ≠ 1) ∧ (∃ g ∈ U10, g.2 ≠ 1) := by
  decide +kernel

end Strata.Instances.JAM
