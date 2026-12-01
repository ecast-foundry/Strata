module

public import ColumnarGSets.Alphabets.Chirality
public import ColumnarGSets.Instances.JAM.Dichotomy
public import ColumnarGSets.Burnside.SubgroupClasses
public meta import ColumnarGSets.Burnside.SubgroupClasses

/-!
# Chiral and achiral JAM configurations (paper §5.4)

The sign map of JAM is the projection onto `K = ℤ/2`: the proper
symmetries `G⁺ = S₃ × {e}` keep the stacking order, the improper ones
(`t = v`) reverse it (and, for buckled options, flip the signs). A stacking
is **achiral** if some improper symmetry fixes it, **chiral** otherwise;
chiral stackings come in enantiomeric pairs.

By `Alphabets/Chirality.lean` and the cycle count, the number `a` of
achiral orbits is read off the improper part of the profile:

  `12 · a = 2 · Σ_{t = v} b^(n/2) · a^(n%2)`.

## Main results

- `card_achiral_jam`, `card_chiral_jam`: the split, for any JAM option, in
  terms of fixed-chain counts; `achiral_of_profile`, `chiral_of_profile`:
  in terms of the profile.
- `achiral_PL`, `achiral_BPL`, `achiral_BU`, `achiral_BBU`: explicit
  formulas.
- **`achiral_BPL_eq_BU`**, **`chiral_BPL_eq_BU`**: BPL and BU have the same
  chiral/achiral split for every `n ≥ 2` (paper `rem:chiral-BPL-BU`), so
  the sign-twisted count does not detect their non-isomorphism for odd `n`.
- **`achiral_BBU_odd`**: every BBU stacking with an odd number of layers is
  chiral.
- **`sphericity`** (paper `rem:usci-cf`): of the ten subgroup classes,
  `U₂, U₄, U₆, U₈, U₉, U₁₀` are homospheric (they contain an improper
  element: their orbits are achiral) and `U₁, U₃, U₅, U₇` are
  enantiospheric (contained in `G⁺ = U₇`: their orbits are chiral pairs).

The full USCI-CF monomial also needs the number of orbits of each type
`G/Uᵢ`, which the marks determine (Lemma 4.5); its closed form for every
`n` is left open, as in the paper.

## References

- Paper §5.4, Thm `thm:chiral-split`, `rem:usci-cf`, `rem:chiral-BPL-BU`.
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets

variable {Atom : Type} {o : OptionType}

/-- The proper symmetries `G⁺ = S₃ × {e}`: those keeping the stacking order. -/
def properSub (Atom : Type) (o : OptionType) : Subgroup (Gs Atom o) :=
  (MonoidHom.snd (jamSpec Atom o).P (jamSpec Atom o).K).ker

lemma mem_properSub {g : Gs Atom o} : g ∈ properSub Atom o ↔ g.2 = 1 := MonoidHom.mem_ker

instance : DecidablePred (· ∈ properSub Atom o) := fun g =>
  decidable_of_iff (g.2 = 1) mem_properSub.symm

/-- `G⁺` has index 2. -/
lemma index_properSub : (properSub Atom o).index = 2 := by
  rw [properSub, Subgroup.index_ker, MonoidHom.range_eq_top.2 Prod.snd_surjective,
    Subgroup.card_top]
  change Nat.card (Multiplicative (ZMod 2)) = 2
  rw [Nat.card_eq_fintype_card]
  rfl

/-! ## The split in terms of fixed chains and profiles -/

variable [Fintype Atom] [DecidableEq Atom] (R : RowSystem (jamSpec Atom o))
  [DecidablePred (· ∈ R)] (n : ℕ)

/-- The improper part of a profile entry: `0` if `t = 1`. -/
def fixImproper (n : ℕ) (x : Bool × ℕ × ℕ) : ℕ := if x.1 then 0 else fixOfProfile n x

/-- The proper part of a profile entry: `0` if `t = v`. -/
def fixProper (n : ℕ) (x : Bool × ℕ × ℕ) : ℕ := if x.1 then fixOfProfile n x else 0

lemma sum_improper :
    ∑ g ∈ Finset.univ.filter (· ∉ properSub Atom o), Nat.card {x : R.chains n // g • x = x} =
      (((Finset.univ : Finset (Gs Atom o)).val.map (profile R)).map (fixImproper n)).sum := by
  rw [Multiset.map_map, Finset.sum_filter]
  refine (Finset.sum_eq_multiset_sum _ _).trans (congrArg _ (Multiset.map_congr rfl fun g _ => ?_))
  rw [natCard_fixed_chains]
  by_cases h : g.2 = 1 <;> simp [fixImproper, fixCount, fixOfProfile, profile, mem_properSub, h]

lemma sum_proper :
    ∑ g ∈ Finset.univ.filter (· ∈ properSub Atom o), Nat.card {x : R.chains n // g • x = x} =
      (((Finset.univ : Finset (Gs Atom o)).val.map (profile R)).map (fixProper n)).sum := by
  rw [Multiset.map_map, Finset.sum_filter]
  refine (Finset.sum_eq_multiset_sum _ _).trans (congrArg _ (Multiset.map_congr rfl fun g _ => ?_))
  rw [natCard_fixed_chains]
  by_cases h : g.2 = 1 <;> simp [fixProper, fixCount, fixOfProfile, profile, mem_properSub, h]

/-- The number of achiral orbits of the valid `n`-layer chains. -/
noncomputable abbrev numAch : ℕ :=
  numAchiral (X := R.chains n) (properSub Atom o) (Subgroup.normal_of_index_eq_two index_properSub)

/-- The number of chiral orbits (enantiomeric pairs). -/
noncomputable abbrev numCh : ℕ :=
  numChiral (X := R.chains n) (properSub Atom o) (Subgroup.normal_of_index_eq_two index_properSub)

/-- **Achiral orbits from the profile**. -/
theorem achiral_of_profile :
    12 * numAch R n =
      2 * (((Finset.univ : Finset (Gs Atom o)).val.map (profile R)).map (fixImproper n)).sum := by
  rw [← sum_improper, ← card_Gs (Atom := Atom) (o := o)]
  exact card_mul_numAchiral _ index_properSub

/-- **Chiral orbits from the profile**. -/
theorem chiral_of_profile :
    12 * numCh R n +
        (((Finset.univ : Finset (Gs Atom o)).val.map (profile R)).map (fixImproper n)).sum =
      (((Finset.univ : Finset (Gs Atom o)).val.map (profile R)).map (fixProper n)).sum := by
  rw [← sum_improper, ← sum_proper, ← card_Gs (Atom := Atom) (o := o)]
  exact card_mul_numChiral _ index_properSub

omit [DecidableEq Atom] [DecidablePred (· ∈ R)] in
/-- Every orbit is achiral or chiral. -/
theorem achiral_add_chiral :
    numAch R n + numCh R n =
      Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) :=
  numAchiral_add_numChiral _ index_properSub

end ColumnarGSets.Instances.JAM

/-! ## The four binary options -/

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets

variable (n : ℕ)

theorem achiral_PL (hn : 2 ≤ n) :
    12 * numAch plRows n = 2 * (3 ^ (n / 2) * 3 ^ (n % 2) + 3 * 3 ^ (n / 2)) := by
  rw [achiral_of_profile, profile_PL]
  have h0 : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)
  simp [fixImproper, fixOfProfile, h0]
  ring

theorem achiral_BPL (hn : 2 ≤ n) :
    12 * numAch bplRows n = 2 * (6 ^ (n / 2) * 6 ^ (n % 2) + 3 * (6 ^ (n / 2) * 0 ^ (n % 2))) := by
  rw [achiral_of_profile, profile_BPL]
  have h0 : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)
  simp [fixImproper, fixOfProfile, h0]
  ring

theorem achiral_BU (hn : 2 ≤ n) :
    12 * numAch buRows n = 2 * (6 ^ (n / 2) * 0 ^ (n % 2) + 3 * (6 ^ (n / 2) * 2 ^ (n % 2))) := by
  rw [achiral_of_profile, profile_BU]
  have h0 : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)
  simp [fixImproper, fixOfProfile, h0]
  ring

theorem achiral_BBU (hn : 2 ≤ n) :
    12 * numAch bbuRows n = 2 * (4 * (12 ^ (n / 2) * 0 ^ (n % 2))) := by
  rw [achiral_of_profile, profile_BBU]
  have h0 : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)
  simp [fixImproper, fixOfProfile, h0]
  ring

/-- **BPL and BU have the same number of achiral orbits** for every `n ≥ 2`. -/
theorem achiral_BPL_eq_BU (hn : 2 ≤ n) : numAch bplRows n = numAch buRows n := by
  have h1 := achiral_BPL n hn
  have h2 := achiral_BU n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] at h1 h2 <;> simp at h1 h2 <;> omega

/-- **BPL and BU have the same chiral/achiral split** for every `n ≥ 2`
(paper `rem:chiral-BPL-BU`): the sign-twisted count does not see that the
two are non-isomorphic `G`-sets for odd `n` (Prop. 5.10). -/
theorem chiral_BPL_eq_BU (hn : 2 ≤ n) : numCh bplRows n = numCh buRows n := by
  have h1 : numAch bplRows n + numCh bplRows n =
      Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .planar) (bplRows.chains n))) :=
    achiral_add_chiral bplRows n
  have h2 : numAch buRows n + numCh buRows n =
      Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (buRows.chains n))) :=
    achiral_add_chiral buRows n
  have h3 := card_orbits_BPL_eq_BU n hn
  have h4 := achiral_BPL_eq_BU n hn
  omega

/-- **Every BBU stacking with an odd number of layers is chiral.** -/
theorem achiral_BBU_odd (hn : 2 ≤ n) (hodd : n % 2 = 1) : numAch bbuRows n = 0 := by
  have h := achiral_BBU n hn
  rw [hodd] at h
  simpa using h

/-! ## Sphericity of the ten subgroup classes (USCI-CF) -/

open ColumnarGSets.Burnside in
/-- **Sphericity** (paper `rem:usci-cf`): a subgroup class is homospheric
(its orbits are achiral) iff it contains an improper element (`t = v`),
and enantiospheric (its orbits come in chiral pairs) iff it lies in
`G⁺ = S₃ × {e} = U₇`. -/
theorem sphericity :
    (∀ g ∈ U1, g.2 = 1) ∧ (∃ g ∈ U2, g.2 ≠ 1) ∧ (∀ g ∈ U3, g.2 = 1) ∧ (∃ g ∈ U4, g.2 ≠ 1) ∧
    (∀ g ∈ U5, g.2 = 1) ∧ (∃ g ∈ U6, g.2 ≠ 1) ∧ (∀ g ∈ U7, g.2 = 1) ∧ (∃ g ∈ U8, g.2 ≠ 1) ∧
    (∃ g ∈ U9, g.2 ≠ 1) ∧ (∃ g ∈ U10, g.2 ≠ 1) := by
  native_decide

end ColumnarGSets.Instances.JAM
