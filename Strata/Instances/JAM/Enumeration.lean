module

public import Strata.Instances.JAM.Canonical
public import Strata.Framework.Flip
public import Strata.Burnside.Enumeration

/-!
# The Closed-Form Theorem for all `n`: closed forms of the JAM orbit counts

The Closed-Form Theorem for the four binary options, for
**every** number of layers `n ≥ 2`, as theorems about the number of orbits
of valid chains. Until now it was verified numerically for `n ≤ 8`
(`Burnside/Enumeration.lean`); here it follows from:

1. Burnside's lemma for any columnar `G`-set (`burnside_fixed`);
2. the fixed chains of `g = (p, t)` counted by cycles of `t` on the
   layers: `aⁿ` for `t = 1`, and `b^(n/2) · a^(n%2)` for `t = v` (the
   reversal pairs the layers), where `a = #{valid rows fixed by g}` and
   `b = #{valid rows fixed by g²}` (`ColumnarSpec.card_fixed_flip`);
3. the **profile** of each option: the 12 triples
   `(t = 1, a, b)`, a finite computation independent of `n`
   (by `decide +kernel` on the group, `orbitFix`: no `native_decide`);
4. arithmetic on the parity of `n`.

## Main results

- `eps`, `jamSpec_isFlip`: JAM is a flip spec, so it uses the counting API
  of `Framework/Flip.lean`.
- `burnside_jam`: `|X_n / G| · 12` from the profile of the row system.
- `card_orbits_of_profile{PL,BPL,BU,BBU}`: the closed form depends only on
  the profile.
- **`card_orbits_PL`, `card_orbits_BPL`, `card_orbits_BU`,
  `card_orbits_BBU`**: `|X_n / G| · 12 = closedFormNum* n` for `n ≥ 2`.
- `sum_fixOfProfile_eq_of_twist`: profiles with the same order-keeping
  part and the same twisted sums give the same Burnside sum for every `n`.
- **`card_orbits_BPL_eq_BU_twist`**: BPL and BU have the same number of
  orbits for every `n`, by that criterion.

## References

- [ADR-0011](../../../docs/adr/0011-burnside-numerical-vs-algebraic.md):
  numerical vs algebraic Burnside; this module is the algebraic side.
- [ADR-0015](../../../docs/adr/0015-columnar-spec-general-site-group.md).
-/

@[expose] public section

namespace Strata.Instances.JAM

open Strata Strata.Framework Strata.Framework.RowSystem Function
open Strata.Framework.ColumnarSpec

variable {Atom : Type} {o : OptionType}

instance : DecidableEq (jamSpec Atom o).K := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

lemma card_Gs : Nat.card (Gs Atom o) = 12 := by
  rw [Nat.card_prod]
  change Nat.card (Equiv.Perm (Fin 3)) * Nat.card (Multiplicative (ZMod 2)) = 12
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := Multiplicative (ZMod 2))]
  decide

/-! ## JAM as a flip spec

The counting API is that of `Framework/Flip.lean` (`fixRows`, `orbitFix`,
`fixCount`, `profile`, `fixOfProfile`), with `ε = eps`. -/

/-- `ε = snd : S₃ × ℤ/2 →* ℤ/2`: whether `g` reverses the layers. -/
abbrev eps : Gs Atom o →* Multiplicative (ZMod 2) :=
  MonoidHom.snd (jamSpec Atom o).P (jamSpec Atom o).K

lemma eps_surjective : Function.Surjective (eps (Atom := Atom) (o := o)) := Prod.snd_surjective

/-- **JAM is a flip spec** through `eps`. -/
lemma jamSpec_isFlip : (jamSpec Atom o).toSpec.IsFlip eps := fun _ => rfl

/-- **Burnside for JAM**: `|X_n / G| · 12`, from the profile. -/
theorem burnside_jam [Fintype Atom] [DecidableEq Atom] (R : RowSystem (jamSpec Atom o))
    [DecidablePred (· ∈ R)] (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 =
      (((Finset.univ : Finset (Gs Atom o)).val.map (profile eps R)).map (fixOfProfile n)).sum := by
  rw [← card_Gs (Atom := Atom) (o := o)]
  exact burnside_profile (S := (jamSpec Atom o).toSpec) eps R jamSpec_isFlip n

end Strata.Instances.JAM

namespace Strata.Instances.JAM

open Strata Strata.Framework
open Strata.Framework.ColumnarSpec

/-! ## Closed forms from profiles

The closed form depends only on the profile. Three profiles occur among
the eight canonical options:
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
    (hP : (Finset.univ : Finset (Gs Atom o)).val.map (profile eps R) = profilePL)
    (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 =
      Burnside.closedFormNumPL n := by
  rw [burnside_jam, hP]
  obtain ⟨m, hm, ⟨rfl, h2, h2'⟩ | ⟨rfl, h2, h2', h3, h4⟩⟩ := two_le_cases hn
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumPL, zero_pow (by omega : m ≠ 0),
      zero_pow (by omega : 2 * m ≠ 0)]
    ring
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumPL, zero_pow (by omega : m ≠ 0),
      pow_succ]
    ring

/-- **Any row system with the BPL profile has the BPL closed form.** -/
theorem card_orbits_of_profileBPL
    (hP : (Finset.univ : Finset (Gs Atom o)).val.map (profile eps R) = profileBPL)
    (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 =
      Burnside.closedFormNumBPL n := by
  rw [burnside_jam, hP]
  obtain ⟨m, hm, ⟨rfl, h2, h2'⟩ | ⟨rfl, h2, h2', h3, h4⟩⟩ := two_le_cases hn
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumBPL, zero_pow (by omega : m ≠ 0),
      zero_pow (by omega : 2 * m ≠ 0)]
    ring
  · simp [fixOfProfile, h2, h2', h4, Burnside.closedFormNumBPL, zero_pow (by omega : m ≠ 0),
      pow_succ]

/-- **Any row system with the BU profile has the BU closed form.** -/
theorem card_orbits_of_profileBU
    (hP : (Finset.univ : Finset (Gs Atom o)).val.map (profile eps R) = profileBU)
    (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 =
      Burnside.closedFormNumBU n := by
  rw [burnside_jam, hP]
  obtain ⟨m, hm, ⟨rfl, h2, h2'⟩ | ⟨rfl, h2, h2', h3, h4⟩⟩ := two_le_cases hn
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumBU, Burnside.closedFormNumBPL,
      zero_pow (by omega : m ≠ 0), zero_pow (by omega : 2 * m ≠ 0)]
    ring
  · simp [fixOfProfile, h2, h2', h4, Burnside.closedFormNumBU, Burnside.closedFormNumBPL,
      zero_pow (by omega : m ≠ 0), pow_succ]
    ring

/-- **Any row system with the BBU profile has the BBU closed form.** -/
theorem card_orbits_of_profileBBU
    (hP : (Finset.univ : Finset (Gs Atom o)).val.map (profile eps R) = profileBBU)
    (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 =
      Burnside.closedFormNumBBU n := by
  rw [burnside_jam, hP]
  obtain ⟨m, hm, ⟨rfl, h2, h2'⟩ | ⟨rfl, h2, h2', h3, h4⟩⟩ := two_le_cases hn
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumBBU, zero_pow (by omega : m ≠ 0),
      zero_pow (by omega : 2 * m ≠ 0)]
    ring
  · simp [fixOfProfile, h2, h2', Burnside.closedFormNumBBU, zero_pow (by omega : m ≠ 0),
      pow_succ]

end Strata.Instances.JAM

/-! ## The four binary options -/

namespace Strata.Instances.JAM

open Strata Strata.Framework
open Strata.Framework.ColumnarSpec

theorem profile_PL :
    (Finset.univ : Finset (Gs Unit .planar)).val.map (profile eps plRows) = profilePL :=
  (profile_eq_orbit eps plRows (mkRow .zero (.pos ()) (.pos ()) : (jamSpec Unit .planar).Row) (fun _ => mem_generated_singleton)).trans (by decide +kernel)

theorem profile_BPL :
    (Finset.univ : Finset (Gs (Fin 2) .planar)).val.map (profile eps bplRows) = profileBPL :=
  (profile_eq_orbit eps bplRows (mkRow .zero (.pos 0) (.pos 1) : (jamSpec (Fin 2) .planar).Row) (fun _ => mem_generated_singleton)).trans (by decide +kernel)

theorem profile_BU :
    (Finset.univ : Finset (Gs (Fin 2) .buckled)).val.map (profile eps buRows) = profileBU :=
  (profile_eq_orbit eps buRows (mkRow .zero (.pos 0) (.neg 0) : (jamSpec (Fin 2) .buckled).Row) (fun _ => mem_generated_singleton)).trans (by decide +kernel)

theorem profile_BBU :
    (Finset.univ : Finset (Gs (Fin 2) .buckled)).val.map (profile eps bbuRows) = profileBBU :=
  (profile_eq_orbit eps bbuRows (mkRow .zero (.pos 0) (.neg 1) : (jamSpec (Fin 2) .buckled).Row) (fun _ => mem_generated_singleton)).trans (by decide +kernel)

/-- **The Closed-Form Theorem, PL, for all `n ≥ 2`.** -/
theorem card_orbits_PL (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Unit .planar) (plRows.chains n))) * 12 =
      Burnside.closedFormNumPL n :=
  card_orbits_of_profilePL _ profile_PL n hn

/-- **The Closed-Form Theorem, BPL, for all `n ≥ 2`.** -/
theorem card_orbits_BPL (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .planar) (bplRows.chains n))) * 12 =
      Burnside.closedFormNumBPL n :=
  card_orbits_of_profileBPL _ profile_BPL n hn

/-- **The Closed-Form Theorem, BU, for all `n ≥ 2`** (same closed form as BPL). -/
theorem card_orbits_BU (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (buRows.chains n))) * 12 =
      Burnside.closedFormNumBU n :=
  card_orbits_of_profileBU _ profile_BU n hn

/-- **The Closed-Form Theorem, BBU, for all `n ≥ 2`.** -/
theorem card_orbits_BBU (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (bbuRows.chains n))) * 12 =
      Burnside.closedFormNumBBU n :=
  card_orbits_of_profileBBU _ profile_BBU n hn

/-! ## Why BPL and BU have the same counts

The two profiles agree on the elements that keep the layer order. On the
elements that reverse it they differ element by element (`v` fixes the six
BPL rows and no BU row, which is why the `G`-sets differ for odd `n`), but
for each value `b = |Fix(g²)|` the sums of `a = |Fix(g)|` agree:
`6 + 0 + 0 + 0 = 0 + 2 + 2 + 2` for `b = 6`, and `0` for `b = 0`. Since a
reversing `g` contributes `b^(n/2)` for even `n` and `b^(n/2) · a` for odd
`n`, these sums are all the Burnside sum sees. -/

/-- The **twisted sum** of a profile at `c`: the sum of `a = |Fix_R(g)|`
over the elements `g` that reverse the layers and have `|Fix_R(g²)| = c`. -/
def twistSum (p : Multiset (Bool × ℕ × ℕ)) (c : ℕ) : ℕ :=
  ((p.filter fun x => x.1 = false ∧ x.2.2 = c).map (·.2.1)).sum

lemma twistSum_cons (x : Bool × ℕ × ℕ) (F : Multiset (Bool × ℕ × ℕ)) (hx : x.1 = false)
    (c : ℕ) : twistSum (x ::ₘ F) c = (if x.2.2 = c then x.2.1 else 0) + twistSum F c := by
  unfold twistSum
  rw [Multiset.filter_cons]
  by_cases h : x.2.2 = c <;> simp [h, hx]

/-- Grouping the odd-`n` contributions of reversing elements by `b`. -/
lemma sum_pow_mul_eq_sum_twist (m : ℕ) (S : Finset ℕ) (F : Multiset (Bool × ℕ × ℕ))
    (hF : ∀ x ∈ F, x.1 = false) (hS : ∀ x ∈ F, x.2.2 ∈ S) :
    (F.map fun x => x.2.2 ^ m * x.2.1).sum = ∑ c ∈ S, c ^ m * twistSum F c := by
  induction F using Multiset.induction_on with
  | empty => simp [twistSum]
  | cons x F ih =>
    have hx := hF x (Multiset.mem_cons_self x F)
    have hxS := hS x (Multiset.mem_cons_self x F)
    rw [Multiset.map_cons, Multiset.sum_cons,
      ih (fun y hy => hF y (Multiset.mem_cons_of_mem hy))
        (fun y hy => hS y (Multiset.mem_cons_of_mem hy))]
    simp only [twistSum_cons x F hx, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq S x.2.2 (fun c => c ^ m * x.2.1), ite_eq_left hxS]

lemma twistSum_filter (p : Multiset (Bool × ℕ × ℕ)) (c : ℕ) :
    twistSum (p.filter fun x => x.1 = false) c = twistSum p c := by
  unfold twistSum
  rw [Multiset.filter_filter]
  congr 2
  exact Multiset.filter_congr fun x _ => by constructor <;> intro h <;> simp_all

/-- **Profiles with the same order-keeping part, the same values of
`|Fix(g²)|` on reversing elements, and the same twisted sums give the same
Burnside sum for every `n`.** -/
theorem sum_fixOfProfile_eq_of_twist (p q : Multiset (Bool × ℕ × ℕ))
    (hkeep : p.filter (fun x => x.1 = true) = q.filter (fun x => x.1 = true))
    (hb : (p.filter fun x => x.1 = false).map (·.2.2) =
      (q.filter fun x => x.1 = false).map (·.2.2))
    (ht : ∀ c ∈ ((p.filter fun x => x.1 = false).map (·.2.2)).toFinset,
      twistSum p c = twistSum q c)
    (n : ℕ) :
    (p.map (fixOfProfile n)).sum = (q.map (fixOfProfile n)).sum := by
  have split (r : Multiset (Bool × ℕ × ℕ)) :
      (r.map (fixOfProfile n)).sum =
        ((r.filter fun x => x.1 = true).map (fixOfProfile n)).sum +
          ((r.filter fun x => x.1 = false).map (fixOfProfile n)).sum := by
    rw [← Multiset.sum_add, ← Multiset.map_add]
    congr 2
    conv_lhs => rw [← Multiset.filter_add_not (fun x : Bool × ℕ × ℕ => x.1 = true) r]
    congr 1
  have flip (r : Multiset (Bool × ℕ × ℕ)) :
      ((r.filter fun x => x.1 = false).map (fixOfProfile n)).sum =
        ((r.filter fun x => x.1 = false).map fun x => x.2.2 ^ (n / 2) * x.2.1 ^ (n % 2)).sum :=
    congrArg _ (Multiset.map_congr rfl fun x hx => by
      simp [fixOfProfile, (Multiset.mem_filter.1 hx).2])
  rw [split p, split q, hkeep, flip p, flip q]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp only [h, pow_zero, mul_one]
    have := congrArg (fun s => (s.map (· ^ (n / 2))).sum) hb
    simpa [Multiset.map_map] using this
  · simp only [h, pow_one]
    set S := ((p.filter fun x => x.1 = false).map (·.2.2)).toFinset
    have hF (r : Multiset (Bool × ℕ × ℕ)) : ∀ x ∈ r.filter (fun x => x.1 = false), x.1 = false :=
      fun x hx => (Multiset.mem_filter.1 hx).2
    have hSp : ∀ x ∈ p.filter (fun x => x.1 = false), x.2.2 ∈ S :=
      fun x hx => Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ hx)
    have hSq : ∀ x ∈ q.filter (fun x => x.1 = false), x.2.2 ∈ S := fun x hx => by
      simp only [S, hb]
      exact Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ hx)
    rw [sum_pow_mul_eq_sum_twist _ S _ (hF p) hSp, sum_pow_mul_eq_sum_twist _ S _ (hF q) hSq]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [twistSum_filter, twistSum_filter, ht c hc]

/-- **BPL and BU have the same number of orbits for every `n`**, for a
structural reason: their profiles have the same order-keeping part and the
same twisted sums (`sum_fixOfProfile_eq_of_twist`), although they differ
element by element on the reversing elements. -/
theorem card_orbits_BPL_eq_BU_twist (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .planar) (bplRows.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (buRows.chains n))) := by
  have h1 := burnside_jam bplRows n
  have h2 := burnside_jam buRows n
  rw [profile_BPL] at h1
  rw [profile_BU] at h2
  have h := sum_fixOfProfile_eq_of_twist profileBPL profileBU (by decide) (by decide)
    (by decide) n
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h1.trans (h.trans h2.symm))

end Strata.Instances.JAM
