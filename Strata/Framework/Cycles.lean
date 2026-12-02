module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Cycles: counting maps that intertwine a permutation with a map

Let `τ` be a permutation of a finite type `ι` and `f : Y → Y` any map.
A map `c : ι → Y` with `c ∘ τ = f ∘ c` (`Function.Semiconj c τ f`) is
determined, on each cycle of `τ`, by its value `y` at one point of the
cycle; the only constraint is that `f^[L] y = y`, where `L` is the length
of the cycle. Hence

  `#{c | c ∘ τ = f ∘ c} = ∏ over the cycles O of τ of #{y | f^[|O|] y = y}`.

This is the combinatorial heart of the fixed-point formula for columnar
`G`-sets (`Framework/FixedPoints.lean`): there `ι` is the set of layers,
`τ` the action of `t ∈ K` on them, `Y` the valid rows, and `f` the action
of `(p, t)` on a row. It is the route to the Closed-Form Theorem for all
`n` (ROADMAP §A).

## Main definitions

- `cycleRep τ O`: a chosen point of the cycle `O`.
- `cycleExp τ i`: an exponent `n` with `τ^[n] (cycleRep τ ⟦i⟧) = i`.

## Main results

- `iterate_eq_of_iterate_eq`: if `τ^[a] r = τ^[b] r` and `y` is fixed by
  `f^[period of r]`, then `f^[a] y = f^[b] y`.
- `semiconjEquiv`: `{c // Semiconj c τ f} ≃ Π O, {y // f^[|O|] y = y}`.
- **`card_semiconj`**: the product formula, with `Nat.card`.
- `card_sameCycle`, **`sum_minimalPeriod_cycles`**: a cycle has as many
  points as its period, so the periods of the cycles add up to `|ι|`.
- `card_cycles_mul_of_period_eq`, `prod_cycles_of_period_eq`: when every
  cycle has the same length `L`, there are `|ι| / L` of them.
- **`card_semiconj_involution`**: for an involution with `a` fixed points,
  `#{c | c ∘ τ = f ∘ c} = |Fix f|^a · |Fix f²|^((|ι| − a) / 2)`.
- `card_semiconj_conj`: the count is invariant under conjugating `τ`.

## References

- [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
-/

@[expose] public section

namespace Strata.Framework

open Function Equiv

variable {ι Y : Type*} [Finite ι] (τ : Perm ι) (f : Y → Y)

/-- The cycles of `τ`, as a quotient of `ι`. -/
abbrev Cycles : Type _ := Quotient (Perm.SameCycle.setoid τ)

/-- There are finitely many cycles (Mathlib has no computable instance). -/
noncomputable instance : Fintype (Cycles τ) := Fintype.ofFinite _

/-- A chosen point of each cycle. -/
noncomputable def cycleRep (O : Cycles τ) : ι := O.out

omit [Finite ι] in
lemma sameCycle_cycleRep (i : ι) :
    τ.SameCycle (cycleRep τ (⟦i⟧ : Cycles τ)) i :=
  Quotient.mk_out (s := Perm.SameCycle.setoid τ) i

/-- An exponent reaching `i` from the chosen point of its cycle. -/
noncomputable def cycleExp (i : ι) : ℕ :=
  Classical.choose (sameCycle_cycleRep τ i).exists_nat_pow_eq

lemma iterate_cycleExp (i : ι) :
    τ^[cycleExp τ i] (cycleRep τ (⟦i⟧ : Cycles τ)) = i := by
  rw [← Perm.coe_pow]
  exact Classical.choose_spec (sameCycle_cycleRep τ i).exists_nat_pow_eq

lemma minimalPeriod_pos (r : ι) : 0 < minimalPeriod τ r :=
  minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts r)

variable {τ f}

/-- Exponents that reach the same point of a cycle act in the same way on
a point fixed by `f^[period]`. -/
lemma iterate_eq_of_iterate_eq {r : ι} {a b : ℕ} (hτ : τ^[a] r = τ^[b] r) {y : Y}
    (hy : f^[minimalPeriod τ r] y = y) : f^[a] y = f^[b] y := by
  have hpos := minimalPeriod_pos τ r
  rw [← iterate_mod_minimalPeriod_eq (n := a), ← iterate_mod_minimalPeriod_eq (n := b)] at hτ
  have hmod : a % minimalPeriod τ r = b % minimalPeriod τ r :=
    (iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)).1 hτ
  have hp : IsPeriodicPt f (minimalPeriod τ r) y := hy
  rw [← hp.iterate_mod_apply a, ← hp.iterate_mod_apply b, hmod]

variable (τ f)

/-- A map intertwining `τ` and `f` is the same as a choice, on each cycle
`O`, of a point fixed by `f^[|O|]`. -/
noncomputable def semiconjEquiv :
    {c : ι → Y // Semiconj c τ f} ≃
      ((O : Cycles τ) → {y : Y // f^[minimalPeriod τ (cycleRep τ O)] y = y}) where
  toFun c O := ⟨c.1 (cycleRep τ O), by
    rw [← (c.2.iterate_right _) (cycleRep τ O), iterate_minimalPeriod]⟩
  invFun w := ⟨fun i => f^[cycleExp τ i] (w ⟦i⟧).1, by
    intro i
    have hcls : (⟦τ i⟧ : Cycles τ) = ⟦i⟧ :=
      Quotient.sound (Perm.SameCycle.refl τ i).apply_right.symm
    show f^[cycleExp τ (τ i)] (w ⟦τ i⟧).1 = f (f^[cycleExp τ i] (w ⟦i⟧).1)
    have hτi := iterate_cycleExp τ (τ i)
    revert hτi
    generalize cycleExp τ (τ i) = a
    rw [hcls]
    intro hτi
    rw [← iterate_succ_apply' f]
    apply iterate_eq_of_iterate_eq _ (w ⟦i⟧).2
    rw [hτi, iterate_succ_apply', iterate_cycleExp]⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    show f^[cycleExp τ i] (c.1 (cycleRep τ ⟦i⟧)) = c.1 i
    rw [← (c.2.iterate_right _) (cycleRep τ ⟦i⟧), iterate_cycleExp]
  right_inv w := by
    funext O
    apply Subtype.ext
    show f^[cycleExp τ (cycleRep τ O)] (w ⟦cycleRep τ O⟧).1 = (w O).1
    have h := iterate_cycleExp τ (cycleRep τ O)
    revert h
    generalize cycleExp τ (cycleRep τ O) = a
    have hO : (⟦cycleRep τ O⟧ : Cycles τ) = O := Quotient.out_eq O
    rw [hO]
    intro h
    have := iterate_eq_of_iterate_eq (a := a) (b := 0) (by rw [h]; rfl) (w O).2
    exact this

/-- **Counting intertwining maps by cycles**:
`#{c | c ∘ τ = f ∘ c} = ∏ over the cycles O of τ of #{y | f^[|O|] y = y}`. -/
theorem card_semiconj :
    Nat.card {c : ι → Y // Semiconj c τ f} =
      ∏ O : Cycles τ, Nat.card {y : Y // f^[minimalPeriod τ (cycleRep τ O)] y = y} := by
  rw [Nat.card_congr (semiconjEquiv τ f), Nat.card_pi]

/-! ## Two explicit cases: the identity and the reversal of `Fin n` -/

section Explicit

variable {Y : Type*} (f : Y → Y)

/-- With `τ = 1` every layer is its own cycle: an intertwining map is any
map into the fixed points of `f`. -/
theorem card_semiconj_one {ι : Type*} [Finite ι] :
    Nat.card {c : ι → Y // Semiconj c (1 : Perm ι) f} = Nat.card {y // f y = y} ^ Nat.card ι := by
  rw [← Nat.card_fun]
  exact Nat.card_congr
    { toFun := fun c i => ⟨c.1 i, (c.2 i).symm⟩
      invFun := fun d => ⟨fun i => (d i).1, fun i => (d i).2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Peeling the outer pair of layers: for the reversal of `Fin (n + 2)`,
an intertwining map is a point fixed by `f ∘ f` (the value on the first
layer; the last one is its image) together with an intertwining map for
the reversal of the `n` inner layers. -/
def semiconjRevSuccSucc (n : ℕ) :
    {c : Fin (n + 2) → Y // Semiconj c Fin.revPerm f} ≃
      {y // f (f y) = y} × {c : Fin n → Y // Semiconj c Fin.revPerm f} where
  toFun c :=
    (⟨c.1 0, by
        have h0 := c.2 0
        have hl := c.2 (Fin.last (n + 1))
        simp only [Fin.revPerm_apply, Fin.rev_zero, Fin.rev_last] at h0 hl
        rw [← h0, ← hl]⟩,
     ⟨fun i => c.1 ⟨i.1 + 1, by omega⟩, by
        intro i
        have h := c.2 ⟨i.1 + 1, by omega⟩
        simp only [Fin.revPerm_apply] at h ⊢
        have e : (⟨(Fin.rev i).1 + 1, by omega⟩ : Fin (n + 2)) = Fin.rev ⟨i.1 + 1, by omega⟩ := by
          ext; simp only [Fin.val_rev]; omega
        rw [e, h]⟩)
  invFun p := ⟨fun j => if h0 : j.1 = 0 then p.1.1 else if hl : j.1 = n + 1 then f p.1.1
      else p.2.1 ⟨j.1 - 1, by have := j.isLt; omega⟩, by
    intro j
    have hj := j.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    by_cases h0 : j.1 = 0
    · rw [dite_eq_left h0, dite_eq_right (by omega), dite_eq_left (by omega)]
    · by_cases hl : j.1 = n + 1
      · rw [dite_eq_right h0, dite_eq_left hl, dite_eq_left (by omega)]
        exact p.1.2.symm
      · rw [dite_eq_right h0, dite_eq_right hl, dite_eq_right (by omega), dite_eq_right (by omega)]
        have h := p.2.2 ⟨j.1 - 1, by omega⟩
        simp only [Fin.revPerm_apply] at h
        have e : (⟨n + 2 - (j.1 + 1) - 1, by omega⟩ : Fin n) = Fin.rev ⟨j.1 - 1, by omega⟩ := by
          ext; simp only [Fin.val_rev]; omega
        rw [e, h]⟩
  left_inv c := by
    apply Subtype.ext
    funext j
    have hj := j.isLt
    dsimp only
    split_ifs with h0 hl
    · exact congrArg c.1 (Fin.ext (by simp [h0]))
    · have h := c.2 0
      simp only [Fin.revPerm_apply, Fin.rev_zero] at h
      rw [← h]
      exact congrArg c.1 (Fin.ext (by simp [hl]))
    · exact congrArg c.1 (Fin.ext (by simp only; omega))
  right_inv p := by
    obtain ⟨⟨y, hy⟩, ⟨c, hc⟩⟩ := p
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp
    · funext i
      have hi := i.isLt
      dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg c (Fin.ext (by simp))

/-- **Intertwining the reversal of the layers**: the `n` layers split into
`n / 2` pairs `{i, rev i}` (cycles of length 2) and, when `n` is odd, one
middle layer (a cycle of length 1). -/
theorem card_semiconj_rev (n : ℕ) :
    Nat.card {c : Fin n → Y // Semiconj c Fin.revPerm f} =
      Nat.card {y // f (f y) = y} ^ (n / 2) * Nat.card {y // f y = y} ^ (n % 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [Nat.zero_div, Nat.zero_mod, pow_zero, mul_one]
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩,
        ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩⟩
    | 1 =>
      simp only [Nat.reduceDiv, Nat.one_mod, pow_zero, pow_one, one_mul]
      exact Nat.card_congr
        { toFun := fun c => ⟨c.1 0, by have := c.2 0; simpa using this.symm⟩
          invFun := fun y => ⟨fun _ => y.1, fun _ => y.2.symm⟩
          left_inv := fun c => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0])
          right_inv := fun _ => rfl }
    | m + 2 =>
      rw [Nat.card_congr (semiconjRevSuccSucc f m), Nat.card_prod, ih m (by omega),
        show (m + 2) / 2 = m / 2 + 1 by omega, show (m + 2) % 2 = m % 2 by omega, pow_succ]
      ring

end Explicit

/-! ## Lengths of the cycles -/

section Periods

/-- **A cycle has as many points as its period.** -/
lemma card_sameCycle (r : ι) : Nat.card {x // τ.SameCycle r x} = minimalPeriod τ r := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have h := MulAction.minimalPeriod_eq_card (a := τ) (b := r)
  have hs : (τ • · : ι → ι) = τ := funext fun x => Perm.smul_def τ x
  rw [hs] at h
  rw [h, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨τ ^ i, Subgroup.zpow_mem_zpowers τ i⟩, hi⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    exact ⟨i, rfl⟩

/-- **The periods of the cycles add up to the number of points.** -/
theorem sum_minimalPeriod_cycles :
    ∑ O : Cycles τ, minimalPeriod τ (cycleRep τ O) = Nat.card ι := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv
      (Quotient.mk (Perm.SameCycle.setoid τ) : ι → Cycles τ)), Nat.card_sigma]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [← card_sameCycle]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  constructor
  · intro h
    exact (Quotient.sound h.symm).trans (Quotient.out_eq O)
  · rintro rfl
    exact sameCycle_cycleRep τ x

/-- When every cycle has length `L`, there are `|ι| / L` cycles. -/
theorem card_cycles_mul_of_period_eq {L : ℕ} (hL : ∀ x, minimalPeriod τ x = L) :
    Nat.card (Cycles τ) * L = Nat.card ι := by
  rw [← sum_minimalPeriod_cycles τ, Nat.card_eq_fintype_card (α := Cycles τ)]
  simp only [hL, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Cycles of equal length**: a function of the cycle lengths multiplies
to its value at `L`, raised to the number `|ι| / L` of cycles. -/
theorem prod_cycles_of_period_eq {M : Type*} [CommMonoid M] {L : ℕ}
    (hL : ∀ x, minimalPeriod τ x = L) (F : ℕ → M) :
    ∏ O : Cycles τ, F (minimalPeriod τ (cycleRep τ O)) = F L ^ (Nat.card ι / L) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty (Cycles τ) := ⟨fun O => Quotient.inductionOn O fun i => hι.false i⟩
    simp [Nat.card_of_isEmpty]
  have hpos : 0 < L := hL (Classical.arbitrary _) ▸ minimalPeriod_pos τ _
  rw [← card_cycles_mul_of_period_eq τ hL, Nat.mul_div_cancel _ hpos,
    Nat.card_eq_fintype_card (α := Cycles τ)]
  simp only [hL, Finset.prod_const, Finset.card_univ]

omit [Finite ι] in
/-- **Conjugate permutations have as many intertwining maps.** -/
theorem card_semiconj_conj (σ : Perm ι) :
    Nat.card {c : ι → Y // Semiconj c (σ * τ * σ⁻¹) f} =
      Nat.card {c : ι → Y // Semiconj c τ f} :=
  Nat.card_congr
    { toFun := fun c => ⟨c.1 ∘ σ, fun x => by
        have := c.2 (σ x)
        simpa [Perm.mul_apply] using this⟩
      invFun := fun c => ⟨c.1 ∘ ⇑σ⁻¹, fun x => by
        have := c.2 (σ⁻¹ x)
        simpa [Perm.mul_apply] using this⟩
      left_inv := fun c => Subtype.ext (funext fun x => by simp)
      right_inv := fun c => Subtype.ext (funext fun x => by simp) }

/-- **Intertwining an involution**: `a` fixed points (cycles of length 1)
and `(|ι| − a) / 2` pairs (cycles of length 2). -/
theorem card_semiconj_involution (hτ : τ * τ = 1) :
    Nat.card {c : ι → Y // Semiconj c τ f} =
      Nat.card {y // f y = y} ^ Nat.card {x // τ x = x} *
        Nat.card {y // f (f y) = y} ^ ((Nat.card ι - Nat.card {x // τ x = x}) / 2) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hper : ∀ x, minimalPeriod τ x = 1 ∨ minimalPeriod τ x = 2 := fun x => by
    have h2 : IsPeriodicPt τ 2 x := by
      show τ^[2] x = x
      rw [iterate_succ_apply, iterate_one, ← Perm.mul_apply, hτ, Perm.one_apply]
    exact (Nat.dvd_prime Nat.prime_two).1 h2.minimalPeriod_dvd
  -- the cycles of length 1 are the fixed points
  have eA : {x // τ x = x} ≃ {O : Cycles τ // minimalPeriod τ (cycleRep τ O) = 1} :=
    { toFun := fun x => ⟨⟦x.1⟧, by
        rw [minimalPeriod_eq_one_iff_isFixedPt]
        exact ((sameCycle_cycleRep τ x.1).apply_eq_self_iff).2 x.2⟩
      invFun := fun O => ⟨cycleRep τ O.1, minimalPeriod_eq_one_iff_isFixedPt.1 O.2⟩
      left_inv := fun x => Subtype.ext
        ((sameCycle_cycleRep τ x.1).eq_of_left
          (((sameCycle_cycleRep τ x.1).apply_eq_self_iff).2 x.2))
      right_inv := fun O => Subtype.ext (Quotient.out_eq O.1) }
  have hA : ((Finset.univ : Finset (Cycles τ)).filter
      fun O => minimalPeriod τ (cycleRep τ O) = 1).card = Nat.card {x // τ x = x} := by
    rw [Nat.card_congr eA, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum := sum_minimalPeriod_cycles τ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun O => minimalPeriod τ (cycleRep τ O) = 1)] at hsum
  have hs1 : ∑ O ∈ (Finset.univ : Finset (Cycles τ)).filter
      (fun O => minimalPeriod τ (cycleRep τ O) = 1), minimalPeriod τ (cycleRep τ O) =
      ((Finset.univ : Finset (Cycles τ)).filter
        fun O => minimalPeriod τ (cycleRep τ O) = 1).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun O hO => (Finset.mem_filter.1 hO).2
  have hs2 : ∑ O ∈ (Finset.univ : Finset (Cycles τ)).filter
      (fun O => ¬ minimalPeriod τ (cycleRep τ O) = 1), minimalPeriod τ (cycleRep τ O) =
      2 * ((Finset.univ : Finset (Cycles τ)).filter
        fun O => ¬ minimalPeriod τ (cycleRep τ O) = 1).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun O hO => (hper _).resolve_left (Finset.mem_filter.1 hO).2
  rw [hs1, hs2, hA] at hsum
  have hB : ((Finset.univ : Finset (Cycles τ)).filter
      fun O => ¬ minimalPeriod τ (cycleRep τ O) = 1).card =
      (Nat.card ι - Nat.card {x // τ x = x}) / 2 := by omega
  have h1 : ∏ O ∈ (Finset.univ : Finset (Cycles τ)).filter
      (fun O => minimalPeriod τ (cycleRep τ O) = 1),
        Nat.card {y : Y // f^[minimalPeriod τ (cycleRep τ O)] y = y} =
      Nat.card {y : Y // f^[1] y = y} ^ ((Finset.univ : Finset (Cycles τ)).filter
        fun O => minimalPeriod τ (cycleRep τ O) = 1).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun O hO => by rw [(Finset.mem_filter.1 hO).2]
  have h2 : ∏ O ∈ (Finset.univ : Finset (Cycles τ)).filter
      (fun O => ¬ minimalPeriod τ (cycleRep τ O) = 1),
        Nat.card {y : Y // f^[minimalPeriod τ (cycleRep τ O)] y = y} =
      Nat.card {y : Y // f^[2] y = y} ^ ((Finset.univ : Finset (Cycles τ)).filter
        fun O => ¬ minimalPeriod τ (cycleRep τ O) = 1).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun O hO => by
      rw [(hper _).resolve_left (Finset.mem_filter.1 hO).2]
  rw [card_semiconj, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun O => minimalPeriod τ (cycleRep τ O) = 1), h1, h2, hA, hB]
  rfl

end Periods

end Strata.Framework
