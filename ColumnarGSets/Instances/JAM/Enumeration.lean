module

public import ColumnarGSets.Instances.JAM.Canonical
public import ColumnarGSets.Framework.FixedPoints
public import ColumnarGSets.Burnside.Enumeration
public meta import ColumnarGSets.Instances.JAM.Spec
public meta import ColumnarGSets.Framework.Spec

/-!
# Theorem 5.7 for all `n`: closed forms of the JAM orbit counts

The paper's Theorem 5.7 (`thm:closed`) for the four binary options, for
**every** number of layers `n ≥ 2`, as theorems about the number of orbits
of valid chains. Until now it was verified numerically for `n ≤ 8`
(`Burnside/Enumeration.lean`); here it follows from:

1. Burnside's lemma for any columnar `G`-set (`burnside_fixed`);
2. the fixed chains of `g = (p, t)` counted by cycles of `t` on the
   layers: `aⁿ` for `t = 1`, and `b^(n/2) · a^(n%2)` for `t = v` (the
   reversal pairs the layers), where `a = #{valid rows fixed by g}` and
   `b = #{valid rows fixed by g²}` (`card_fixed_jam`);
3. the **profile** of each option: the 12 triples
   `(t = 1, a, b)`, a finite computation independent of `n`
   (`native_decide`);
4. arithmetic on the parity of `n`.

## Main results

- `card_fixed_jam`: `|Fix(g)|` on valid `n`-layer chains, for any row
  system.
- `burnside_jam`: `|X_n / G| · 12 = Σ_g fixCount R n g`.
- `card_orbits_of_profile{PL,BPL,BU,BBU}`: the closed form depends only on
  the profile.
- **`card_orbits_PL`, `card_orbits_BPL`, `card_orbits_BU`,
  `card_orbits_BBU`**: `|X_n / G| · 12 = closedFormNum* n` for `n ≥ 2`.

## References

- Paper §5, Lemma 5.2, `lem:fixed`, `tab:fixed`, Thm 5.7 (`thm:closed`).
- [ADR-0011](../../../docs/adr/0011-burnside-numerical-vs-algebraic.md):
  numerical vs algebraic Burnside; this module is the algebraic side.
- [ADR-0015](../../../docs/adr/0015-columnar-spec-general-site-group.md).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Framework.RowSystem Function

variable {Atom : Type} {o : OptionType}

instance : DecidableEq (jamSpec Atom o).K := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

lemma card_Gs : Nat.card (Gs Atom o) = 12 := by
  rw [Nat.card_prod]
  change Nat.card (Equiv.Perm (Fin 3)) * Nat.card (Multiplicative (ZMod 2)) = 12
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := Multiplicative (ZMod 2))]
  decide

variable [Fintype Atom] [DecidableEq Atom]
  (R : RowSystem (jamSpec Atom o)) [DecidablePred (· ∈ R)]

/-! ## Fixed rows and fixed chains -/

/-- The number of valid rows fixed by `g`. -/
def fixRows (g : Gs Atom o) : ℕ :=
  (Finset.univ.filter fun w : (jamSpec Atom o).Row => w ∈ R ∧ g • w = w).card

lemma natCard_fixRows (g : Gs Atom o) : Nat.card {w : R // g • w = w} = fixRows R g := by
  rw [fixRows, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun w => ⟨w.1.1, w.1.2, congrArg Subtype.val w.2⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, Subtype.ext w.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `|Fix(g)|` on valid `n`-layer chains: `aⁿ` if `g` does not flip the
layers, `b^(n/2) · a^(n%2)` if it does (`a`, `b`: valid rows fixed by
`g`, `g²`). -/
def fixCount (n : ℕ) (g : Gs Atom o) : ℕ :=
  if g.2 = 1 then fixRows R g ^ n else fixRows R (g * g) ^ (n / 2) * fixRows R g ^ (n % 2)

theorem card_fixed_jam (n : ℕ) (g : Gs Atom o) :
    Nat.card {c : (jamSpec Atom o).Chain n // c ∈ R.chains n ∧ g • c = c} = fixCount R n g := by
  rw [card_fixed_chains_eq_semiconj]
  obtain ⟨p, t⟩ := g
  rcases Z2.eq_one_or_eq_v t with h | h
  · have hτ : (jamSpec Atom o).layerAct n t = 1 := by
      rw [jamSpec_layerAct, h]; exact map_one _
    rw [hτ, card_semiconj_one, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
      natCard_fixRows, fixCount]
    dsimp only
    split_ifs
    · rfl
    · contradiction
  · have hτ : (jamSpec Atom o).layerAct n t = Fin.revPerm := by
      rw [jamSpec_layerAct, h]; exact layerFlip_v
    have hne : ¬ t = 1 := fun e =>
      (by decide : ¬ (Z2.v : Multiplicative (ZMod 2)) = 1) (h ▸ e)
    rw [hτ, card_semiconj_rev]
    simp only [smul_smul]
    rw [natCard_fixRows, natCard_fixRows, fixCount]
    dsimp only
    simp only [hne, ite_false]

/-- **Burnside for JAM**: `|X_n / G| · 12 = Σ_g fixCount R n g`. -/
theorem burnside_jam (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 =
      ∑ g : Gs Atom o, fixCount R n g := by
  rw [← card_Gs (Atom := Atom) (o := o), burnside_fixed]
  exact Finset.sum_congr rfl fun g _ => card_fixed_jam R n g

/-! ## Profiles -/

/-- The profile of `g`: whether it fixes the layer order, and the numbers
of valid rows fixed by `g` and by `g²`. -/
def profile (g : Gs Atom o) : Bool × ℕ × ℕ :=
  (decide (g.2 = 1), fixRows R g, fixRows R (g * g))

/-- `|Fix|` as a function of the profile. -/
def fixOfProfile (n : ℕ) (x : Bool × ℕ × ℕ) : ℕ :=
  if x.1 then x.2.1 ^ n else x.2.2 ^ (n / 2) * x.2.1 ^ (n % 2)

lemma sum_fixCount_eq (n : ℕ) :
    ∑ g : Gs Atom o, fixCount R n g =
      (((Finset.univ : Finset (Gs Atom o)).val.map (profile R)).map (fixOfProfile n)).sum := by
  rw [Multiset.map_map]
  refine (Finset.sum_eq_multiset_sum _ _).trans (congrArg _ (Multiset.map_congr rfl fun g _ => ?_))
  by_cases h : g.2 = 1 <;> simp [fixCount, fixOfProfile, profile, h]

end ColumnarGSets.Instances.JAM

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework

/-! ## Closed forms from profiles

The closed form depends only on the profile. Three profiles occur among
the eight canonical options (paper `tab:option-summary`, `rem:option-5`):
the PL one, the BPL one (shared by option 5), the BU one (shared by
option 6) and the BBU one (shared by options 7 and 8). -/

/-- The profile of PL. -/
abbrev profilePL : Multiset (Bool × ℕ × ℕ) :=
  {(true, 3, 3), (true, 1, 3), (true, 1, 3), (true, 1, 3), (true, 0, 0), (true, 0, 0),
   (false, 3, 3), (false, 1, 3), (false, 1, 3), (false, 1, 3), (false, 0, 0), (false, 0, 0)}

/-- The profile of BPL (and of option 5). -/
abbrev profileBPL : Multiset (Bool × ℕ × ℕ) :=
  {(true, 6, 6), (true, 0, 6), (true, 0, 6), (true, 0, 6), (true, 0, 0), (true, 0, 0),
   (false, 6, 6), (false, 0, 6), (false, 0, 6), (false, 0, 6), (false, 0, 0), (false, 0, 0)}

/-- The profile of BU (and of option 6). -/
abbrev profileBU : Multiset (Bool × ℕ × ℕ) :=
  {(true, 6, 6), (true, 0, 6), (true, 0, 6), (true, 0, 6), (true, 0, 0), (true, 0, 0),
   (false, 0, 6), (false, 2, 6), (false, 2, 6), (false, 2, 6), (false, 0, 0), (false, 0, 0)}

/-- The profile of BBU (and of options 7 and 8). -/
abbrev profileBBU : Multiset (Bool × ℕ × ℕ) :=
  {(true, 12, 12), (true, 0, 12), (true, 0, 12), (true, 0, 12), (true, 0, 0), (true, 0, 0),
   (false, 0, 12), (false, 0, 12), (false, 0, 12), (false, 0, 12), (false, 0, 0),
   (false, 0, 0)}

/-- Parity bookkeeping: write `n` as `2m` or `2m + 1`. -/
lemma two_le_cases {n : ℕ} (hn : 2 ≤ n) :
    ∃ m, 1 ≤ m ∧ ((n = 2 * m ∧ n / 2 = m ∧ n % 2 = 0) ∨
      (n = 2 * m + 1 ∧ n / 2 = m ∧ n % 2 = 1 ∧ (n - 1) / 2 = m ∧ (n + 1) / 2 = m + 1)) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact ⟨m, by omega, Or.inl ⟨rfl, by omega, by omega⟩⟩
  · exact ⟨m, by omega, Or.inr ⟨rfl, by omega, by omega, by omega, by omega⟩⟩

variable {Atom : Type} {o : OptionType} [Fintype Atom] [DecidableEq Atom]
  (R : RowSystem (jamSpec Atom o)) [DecidablePred (· ∈ R)]

/-- **Any row system with the PL profile has the PL closed form.** -/
theorem card_orbits_of_profilePL
    (hP : (Finset.univ : Finset (Gs Atom o)).val.map (profile R) = profilePL)
    (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 =
      Burnside.closedFormNumPL n := by
  rw [burnside_jam, sum_fixCount_eq, hP]
  obtain ⟨m, hm, ⟨rfl, h2, h2'⟩ | ⟨rfl, h2, h2', h3, h4⟩⟩ := two_le_cases hn
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumPL, zero_pow (by omega : m ≠ 0),
      zero_pow (by omega : 2 * m ≠ 0)]
    ring
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumPL, zero_pow (by omega : m ≠ 0),
      pow_succ]
    ring

/-- **Any row system with the BPL profile has the BPL closed form.** -/
theorem card_orbits_of_profileBPL
    (hP : (Finset.univ : Finset (Gs Atom o)).val.map (profile R) = profileBPL)
    (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 =
      Burnside.closedFormNumBPL n := by
  rw [burnside_jam, sum_fixCount_eq, hP]
  obtain ⟨m, hm, ⟨rfl, h2, h2'⟩ | ⟨rfl, h2, h2', h3, h4⟩⟩ := two_le_cases hn
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumBPL, zero_pow (by omega : m ≠ 0),
      zero_pow (by omega : 2 * m ≠ 0)]
    ring
  · simp [fixOfProfile, h2, h2', h4, Burnside.closedFormNumBPL, zero_pow (by omega : m ≠ 0),
      pow_succ]

/-- **Any row system with the BU profile has the BU closed form.** -/
theorem card_orbits_of_profileBU
    (hP : (Finset.univ : Finset (Gs Atom o)).val.map (profile R) = profileBU)
    (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 =
      Burnside.closedFormNumBU n := by
  rw [burnside_jam, sum_fixCount_eq, hP]
  obtain ⟨m, hm, ⟨rfl, h2, h2'⟩ | ⟨rfl, h2, h2', h3, h4⟩⟩ := two_le_cases hn
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumBU, Burnside.closedFormNumBPL,
      zero_pow (by omega : m ≠ 0), zero_pow (by omega : 2 * m ≠ 0)]
    ring
  · simp [fixOfProfile, h2, h2', h4, Burnside.closedFormNumBU, Burnside.closedFormNumBPL,
      zero_pow (by omega : m ≠ 0), pow_succ]
    ring

/-- **Any row system with the BBU profile has the BBU closed form.** -/
theorem card_orbits_of_profileBBU
    (hP : (Finset.univ : Finset (Gs Atom o)).val.map (profile R) = profileBBU)
    (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 =
      Burnside.closedFormNumBBU n := by
  rw [burnside_jam, sum_fixCount_eq, hP]
  obtain ⟨m, hm, ⟨rfl, h2, h2'⟩ | ⟨rfl, h2, h2', h3, h4⟩⟩ := two_le_cases hn
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumBBU, zero_pow (by omega : m ≠ 0),
      zero_pow (by omega : 2 * m ≠ 0)]
    ring
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumBBU, zero_pow (by omega : m ≠ 0),
      pow_succ]

end ColumnarGSets.Instances.JAM

/-! ## The four binary options -/

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework

theorem profile_PL :
    (Finset.univ : Finset (Gs Unit .planar)).val.map (profile plRows) = profilePL := by
  native_decide

theorem profile_BPL :
    (Finset.univ : Finset (Gs (Fin 2) .planar)).val.map (profile bplRows) = profileBPL := by
  native_decide

theorem profile_BU :
    (Finset.univ : Finset (Gs (Fin 2) .buckled)).val.map (profile buRows) = profileBU := by
  native_decide

theorem profile_BBU :
    (Finset.univ : Finset (Gs (Fin 2) .buckled)).val.map (profile bbuRows) = profileBBU := by
  native_decide

/-- **Theorem 5.7, PL, for all `n ≥ 2`.** -/
theorem card_orbits_PL (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Unit .planar) (plRows.chains n))) * 12 =
      Burnside.closedFormNumPL n :=
  card_orbits_of_profilePL _ profile_PL n hn

/-- **Theorem 5.7, BPL, for all `n ≥ 2`.** -/
theorem card_orbits_BPL (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .planar) (bplRows.chains n))) * 12 =
      Burnside.closedFormNumBPL n :=
  card_orbits_of_profileBPL _ profile_BPL n hn

/-- **Theorem 5.7, BU, for all `n ≥ 2`** (same closed form as BPL). -/
theorem card_orbits_BU (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (buRows.chains n))) * 12 =
      Burnside.closedFormNumBU n :=
  card_orbits_of_profileBU _ profile_BU n hn

/-- **Theorem 5.7, BBU, for all `n ≥ 2`.** -/
theorem card_orbits_BBU (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (bbuRows.chains n))) * 12 =
      Burnside.closedFormNumBBU n :=
  card_orbits_of_profileBBU _ profile_BBU n hn

end ColumnarGSets.Instances.JAM
