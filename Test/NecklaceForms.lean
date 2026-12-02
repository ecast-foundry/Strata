module

public import Test.Necklaces
public import Strata.Framework.FixedPoints
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Totient

/-!
# Test: closed forms for periodic stacks

The orbit counts of `Test/Necklaces.lean`, for **every** period `k`, from
the framework's cycle formula (`burnside_cycles`):

* a rotation by `a` splits the `k` positions into `k / ord(a)` cycles of
  length `ord(a)` (`minimalPeriod_add`, `prod_cycles_of_period_eq`);
* a row is fixed by `g^L` iff the colour swap of `g` is trivial after `L`
  steps (`card_fixedRows`);
* `ℤ/k` has `φ(d)` elements of order `d` for each `d ∣ k`.

For bracelets, the reflections `x ↦ -x - i` are involutions
(`card_semiconj_involution`); conjugating by a rotation shifts `i` by an even
amount (`refl_conj`, `card_semiconj_conj`), so each reflection is conjugate
to the reversal `Fin.rev` (`refl_one_eq_rev`, `card_semiconj_rev`) or, for
even `k` and even `i`, to `x ↦ -x`, which fixes two positions
(`card_fixed_refl_zero`). Either way both colour choices together contribute
`2^(k/2 + 1)` (`refl_colour_sum`).

## Main results

- **`necklaces_closed`**: `2k · N(k) = Σ_{d ∣ k} φ(d) (2^(k/d) + [d even] 2^(k/d))`,
  the number `N(k)` of binary necklaces of length `k` with interchangeable
  colours (OEIS A000013).
- **`bracelets_closed`**: `4k · B(k) = Σ_{d ∣ k} φ(d) (2^(k/d) + [d even] 2^(k/d))
  + k · 2^(k/2 + 1)`, the number `B(k)` of binary bracelets (turning over
  allowed, OEIS A000011).
-/

@[expose] public section

namespace Strata.Test.Necklaces

open Strata Strata.Framework Function

/-! ## Rotations -/

lemma add_right_iterate_apply' {A : Type*} [AddMonoid A] (i x : A) (m : ℕ) :
    (· + i)^[m] x = x + m • i := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply, ih, succ_nsmul', add_assoc]

lemma add_left_iterate_apply' {A : Type*} [AddMonoid A] (i x : A) (m : ℕ) :
    (i + ·)^[m] x = m • i + x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply, ih, succ_nsmul, add_assoc]

/-- **Every cycle of a rotation has length the order of the rotation.** -/
lemma minimalPeriod_add {A : Type*} [AddCommGroup A] (i x : A) :
    minimalPeriod (· + i) x = addOrderOf i := by
  rw [show addOrderOf i = minimalPeriod (i + ·) 0 from rfl, minimalPeriod_eq_minimalPeriod_iff]
  intro m
  simp only [IsPeriodicPt, IsFixedPt, add_right_iterate_apply', add_left_iterate_apply', add_zero]
  exact ⟨fun h => by simpa using h, fun h => by rw [h, add_zero]⟩

/-- The layer action of `necklaceSpec n` on its own period is a rotation. -/
lemma necklace_layerAct (n : ℕ) (t : (necklaceSpec n).K) :
    ⇑((necklaceSpec n).layerAct (n + 1) t) =
      (fun y : ZMod (n + 1) => y + Multiplicative.toAdd t.1) := by
  funext y
  simp [necklaceSpec, periodicSpec, layerDih, rotHom, dihAct]
  rfl

/-! ## Fixed rows -/

section Rows

variable (n : ℕ) (H : Type) [Group H] (ρ : H →* DihedralGroup (n + 1))

/-- The only site of a periodic spec. -/
def site0 : Fin (periodicSpec n H ρ).r := ⟨0, show 0 < 1 from Nat.one_pos⟩

lemma eq_site0 (j : Fin (periodicSpec n H ρ).r) : j = site0 n H ρ :=
  Fin.ext (by have := j.isLt; change j.val < 1 at this; change j.val = 0; omega)

/-- **Fixed rows**: a row is fixed by `g` iff the colour swap of `g` is
trivial; then both rows are fixed, otherwise none. -/
lemma card_fixedRows (g : (periodicSpec n H ρ).P × (periodicSpec n H ρ).K) :
    Nat.card {w : allRows n H ρ // g • w = w} = if g.2.2 = 1 then 2 else 0 := by
  have h2 : ∀ x : (periodicSpec n H ρ).Row, (g • x) (site0 n H ρ) =
      involutionHom (Equiv.swap false true) (Equiv.swap_mul_self false true) g.2.2
        (x (site0 n H ρ)) := fun x => by
    rw [ProductSpec.row_smul_apply,
      eq_site0 n H ρ (((periodicSpec n H ρ).colAct g.1)⁻¹ (site0 n H ρ))]
    rfl
  have e : {w : allRows n H ρ // g • w = w} ≃
      {b : Bool // involutionHom (Equiv.swap false true) (Equiv.swap_mul_self false true) g.2.2 b
        = b} :=
    { toFun := fun w => ⟨w.1.1 (site0 n H ρ), by
        have := congrArg (fun x : allRows n H ρ => x.1 (site0 n H ρ)) w.2
        exact (h2 w.1).symm.trans this⟩
      invFun := fun b => ⟨⟨fun _ => b.1, trivial⟩, by
        apply Subtype.ext
        funext j
        rw [eq_site0 n H ρ j]
        exact (h2 _).trans b.2⟩
      left_inv := fun w => by
        apply Subtype.ext
        apply Subtype.ext
        funext j
        rw [eq_site0 n H ρ j]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  rcases Z2.eq_one_or_eq_v g.2.2 with h | h
  · rw [h, involutionHom_one, show (if (1 : Multiplicative (ZMod 2)) = 1 then 2 else 0) = 2 from rfl,
      Nat.card_eq_fintype_card]
    decide
  · rw [h, involutionHom_v, show (if Z2.v = 1 then 2 else 0) = 0 from rfl,
      Nat.card_eq_fintype_card]
    decide

end Rows

/-- `v^L = 1` in `ℤ/2` iff `L` is even. -/
lemma v_pow_eq_one_iff (L : ℕ) : Z2.v ^ L = 1 ↔ Even L := by
  have hv2 : Z2.v ^ 2 = 1 := by decide
  rcases Nat.even_or_odd' L with ⟨m, rfl | rfl⟩
  · rw [pow_mul, hv2, one_pow]
    exact ⟨fun _ => even_two_mul m, fun _ => rfl⟩
  · rw [pow_succ, pow_mul, hv2, one_pow, one_mul]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (Nat.not_even_two_mul_add_one m)⟩

/-! ## Necklaces -/

/-- Sum over `ℤ/k` of a function of the order, grouped by the order. -/
lemma sum_addOrderOf (k : ℕ) [NeZero k] (F : ℕ → ℕ) :
    ∑ a : ZMod k, F (addOrderOf a) = ∑ d ∈ k.divisors, Nat.totient d * F d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := addOrderOf) (t := k.divisors)
    (fun a _ => Nat.mem_divisors.2 ⟨by simpa [ZMod.card] using addOrderOf_dvd_card (x := a),
      NeZero.ne k⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
    smul_eq_mul]
  congr 1
  have := IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod k) (d := d)
    (by simpa [ZMod.card] using Nat.dvd_of_mem_divisors hd)
  simpa using this

/-- The fixed chains of `g`, cycle by cycle, for a necklace: every cycle has
length `ord(a)`, where `a` is the rotation of `g`. -/
lemma prod_fix_necklace (n : ℕ) (g : (necklaceSpec n).P × (necklaceSpec n).K) :
    ∏ O : Cycles ((necklaceSpec n).layerAct (n + 1) g.2),
        Nat.card {w : allRows n _ (rotHom (n + 1)) //
          (g ^ minimalPeriod ((necklaceSpec n).layerAct (n + 1) g.2)
            (cycleRep ((necklaceSpec n).layerAct (n + 1) g.2) O)) • w = w} =
      (if g.2.2 ^ addOrderOf (Multiplicative.toAdd g.2.1) = 1 then 2 else 0) ^
        ((n + 1) / addOrderOf (Multiplicative.toAdd g.2.1)) := by
  have hL : ∀ x, minimalPeriod ((necklaceSpec n).layerAct (n + 1) g.2) x =
      addOrderOf (Multiplicative.toAdd g.2.1) := fun x => by
    rw [necklace_layerAct]
    exact minimalPeriod_add _ _
  refine (prod_cycles_of_period_eq _ hL
    (fun m => Nat.card {w : allRows n _ (rotHom (n + 1)) // (g ^ m) • w = w})).trans ?_
  rw [card_fixedRows, Nat.card_eq_fintype_card, Fintype.card_fin, Prod.pow_snd]
  rfl

/-- The contribution of one rotation, both colour choices together. -/
lemma sum_colour (L k : ℕ) (hL : 0 < L) (hLk : L ∣ k) (hk : 0 < k) :
    ∑ s : Multiplicative (ZMod 2), (if s ^ L = 1 then 2 else 0) ^ (k / L) =
      2 ^ (k / L) + if Even L then 2 ^ (k / L) else 0 := by
  rw [show (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Z2.v} from by decide,
    Finset.sum_pair (by decide), one_pow]
  simp only [↓reduceIte]
  congr 1
  have hpos : k / L ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hk hLk) hL).ne'
  by_cases h : Even L
  · simp [(v_pow_eq_one_iff L).2 h, h]
  · simp [show ¬ Z2.v ^ L = 1 from fun h' => h ((v_pow_eq_one_iff L).1 h'), h, zero_pow hpos]

/-- **Binary necklaces of length `k = n + 1`, colours interchangeable
(OEIS A000013), for every `k`**:
`2k · N(k) = Σ_{d ∣ k} φ(d) (2^(k/d) + [d even] 2^(k/d))`. -/
theorem necklaces_closed (n : ℕ) :
    necklaces n * (2 * (n + 1)) =
      ∑ d ∈ (n + 1).divisors,
        Nat.totient d * (2 ^ ((n + 1) / d) + if Even d then 2 ^ ((n + 1) / d) else 0) := by
  have h := ProductSpec.burnside_cycles (allRows n _ (rotHom (n + 1))) (k := n + 1)
  have hG : Nat.card ((necklaceSpec n).P × (necklaceSpec n).K) = 2 * (n + 1) := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (Equiv.Perm (Fin 1) × (Multiplicative (ZMod (n + 1)) ×
      Multiplicative (ZMod 2))) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card,
      Nat.factorial_one]
    ring
  rw [hG] at h
  rw [necklaces, h]
  refine Eq.trans (Finset.sum_congr rfl fun g _ => prod_fix_necklace n g) ?_
  change ∑ g : Equiv.Perm (Fin 1) × (Multiplicative (ZMod (n + 1)) × Multiplicative (ZMod 2)),
      (if g.2.2 ^ addOrderOf (Multiplicative.toAdd g.2.1) = 1 then 2 else 0) ^
        ((n + 1) / addOrderOf (Multiplicative.toAdd g.2.1)) = _
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), Fintype.sum_prod_type]
  dsimp only
  have hk : 0 < n + 1 := Nat.succ_pos n
  rw [Finset.sum_congr rfl fun a _ => sum_colour _ _ (addOrderOf_pos _) (by
      simpa [ZMod.card] using addOrderOf_dvd_card (x := Multiplicative.toAdd a)) hk]
  rw [← sum_addOrderOf (n + 1)]
  exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ => rfl

/-- Cross-check with the kernel enumeration of `Test/Necklaces.lean`: the
closed form at `k = 8` gives the `20` necklaces counted directly. -/
example : necklaces 7 = 20 := by
  have h : necklaces 7 * (2 * (7 + 1)) = 320 := (necklaces_closed 7).trans (by decide)
  omega

/-- info: 'Strata.Test.Necklaces.necklaces_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms necklaces_closed

/-! ## Bracelets: the reflections -/

section Bracelets

/-- The reflection `x ↦ -x - i` of the positions. -/
abbrev refl (k : ℕ) (i : ZMod k) : Equiv.Perm (ZMod k) := dihPerm k (DihedralGroup.sr i)

/-- Conjugating a reflection by a rotation shifts it by twice the rotation. -/
lemma refl_conj (k : ℕ) (t j : ZMod k) :
    Equiv.addRight j * refl k t * (Equiv.addRight j)⁻¹ = refl k (t - 2 * j) := by
  ext x
  simp only [refl, dihPerm, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.addRight_symm,
    Equiv.coe_addRight, Equiv.coe_fn_mk]
  ring

/-- A reflection is an involution. -/
lemma refl_mul_self (k : ℕ) (i : ZMod k) : refl k i * refl k i = 1 := by
  ext x
  simp only [refl, dihPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
  ring

/-- `x ↦ -x - 1` is the reversal of `Fin (n + 1)`. -/
lemma refl_one_eq_rev (n : ℕ) : (refl (n + 1) 1 : Equiv.Perm (Fin (n + 1))) = Fin.revPerm := by
  ext x
  have hn : ((n : ℕ) : ZMod (n + 1)) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast ZMod.natCast_self (n + 1)
  have hx : (x : ZMod (n + 1)) = ((ZMod.val (x : ZMod (n + 1)) : ℕ) : ZMod (n + 1)) :=
    (ZMod.natCast_zmod_val (x : ZMod (n + 1))).symm
  have hlt : ZMod.val (x : ZMod (n + 1)) < n + 1 := x.isLt
  have hrev : @id (ZMod (n + 1)) (Fin.rev x) =
      ((n - ZMod.val (x : ZMod (n + 1)) : ℕ) : ZMod (n + 1)) := by
    apply ZMod.val_injective (n + 1)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    refine (Fin.val_rev (n := n + 1) x).trans ?_
    show n + 1 - ((x : Fin (n + 1)).val + 1) = n - (x : Fin (n + 1)).val
    omega
  show (-(x : ZMod (n + 1)) - 1 : ZMod (n + 1)) = @id (ZMod (n + 1)) (Fin.rev x)
  rw [hrev, Nat.cast_sub (by omega), hn]
  conv_lhs => rw [hx]
  ring_nf

/-- `x ↦ -x` fixes exactly two positions when the period is even. -/
lemma card_fixed_refl_zero (m : ℕ) :
    Nat.card {x : ZMod (2 * m + 1 + 1) // refl (2 * m + 1 + 1) 0 x = x} = 2 := by
  have e : {x : ZMod (2 * m + 1 + 1) // refl (2 * m + 1 + 1) 0 x = x} ≃ Bool :=
    { toFun := fun x => decide (x.1 ≠ 0)
      invFun := fun b => if b then ⟨((m + 1 : ℕ) : ZMod (2 * m + 1 + 1)), by
          simp only [refl, dihPerm, Equiv.coe_fn_mk]
          rw [sub_zero, ZMod.neg_eq_self_iff]
          right
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          ring⟩
        else ⟨0, by simp [refl, dihPerm]⟩
      left_inv := fun x => by
        have hx := x.2
        simp only [refl, dihPerm, Equiv.coe_fn_mk] at hx
        rw [sub_zero, ZMod.neg_eq_self_iff] at hx
        rcases hx with h | h
        · apply Subtype.ext
          simp [h]
        · have h1 : x.1 ≠ 0 := by
            intro h0
            rw [h0, ZMod.val_zero] at h
            omega
          apply Subtype.ext
          simp only [ne_eq, h1, not_false_eq_true, decide_true, ↓reduceIte]
          rw [← ZMod.natCast_zmod_val x.1]
          congr 1
          omega
      right_inv := fun b => by
        cases b
        · simp
        · simp only [↓reduceIte, ne_eq, decide_eq_true_eq]
          intro h
          have := congrArg ZMod.val h
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
          omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The layer action of `braceletSpec n` on its own period is `D_{n+1}` acting on
the positions. -/
lemma bracelet_layerAct (n : ℕ) (t : (braceletSpec n).K) :
    ((braceletSpec n).layerAct (n + 1) t : Equiv.Perm (ZMod (n + 1))) = dihPerm (n + 1) t.1 := by
  ext y
  simp [braceletSpec, periodicSpec, layerDih, dihAct]
  rfl

/-- The colour factor of a fixed-row count. -/
abbrev colourFix (s : Multiplicative (ZMod 2)) : ℕ := if s = 1 then 2 else 0

/-- **Fixed chains of a reflection.** For `k = n + 1` even and `i` even the
reflection is conjugate to `x ↦ -x` (two fixed positions); otherwise to the
reversal `Fin.rev`. -/
lemma card_fix_refl (n : ℕ) (g : (braceletSpec n).P × (braceletSpec n).K) (i : ZMod (n + 1))
    (hg : g.2.1 = DihedralGroup.sr i) :
    Nat.card {c : (braceletSpec n).Chain (n + 1) //
        c ∈ (allRows n (DihedralGroup (n + 1)) (MonoidHom.id _)).chains (n + 1) ∧ g • c = c} =
      if Even (n + 1) ∧ Even (ZMod.val i) then colourFix g.2.2 ^ 2 * 2 ^ ((n + 1 - 2) / 2)
      else 2 ^ ((n + 1) / 2) * colourFix g.2.2 ^ ((n + 1) % 2) := by
  set R := allRows n (DihedralGroup (n + 1)) (MonoidHom.id _)
  have hτ : (braceletSpec n).layerAct (n + 1) g.2 = refl (n + 1) i := by
    rw [bracelet_layerAct, hg]
  have hf1 : Nat.card {w : R // g • w = w} = colourFix g.2.2 := card_fixedRows _ _ _ g
  have hf2 : Nat.card {w : R // g • g • w = w} = 2 := by
    have h := card_fixedRows _ _ _ (g * g)
    simp only [mul_smul] at h
    rw [h]
    show (if g.2.2 * g.2.2 = 1 then 2 else 0) = 2
    rcases Z2.eq_one_or_eq_v g.2.2 with h' | h' <;> rw [h'] <;> decide
  rw [ProductSpec.card_fixed_chains_eq_semiconj R g, hτ]
  split_ifs with hc
  · obtain ⟨⟨m', hm'⟩, ⟨q, hq⟩⟩ := hc
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨(n - 1) / 2, by omega⟩
    have hi : refl (2 * m + 1 + 1) i = Equiv.addRight (-(q : ZMod (2 * m + 1 + 1))) *
        refl (2 * m + 1 + 1) 0 * (Equiv.addRight (-(q : ZMod (2 * m + 1 + 1))))⁻¹ := by
      rw [refl_conj]
      congr 1
      rw [← ZMod.natCast_zmod_val i, hq]
      push_cast
      ring
    rw [hi]
    refine (card_semiconj_conj (ι := Fin (2 * m + 1 + 1)) (τ := refl (2 * m + 1 + 1) 0)
      (f := fun w : R => g • w) (Equiv.addRight (-(q : ZMod (2 * m + 1 + 1))))).trans ?_
    refine (card_semiconj_involution (ι := Fin (2 * m + 1 + 1)) (refl (2 * m + 1 + 1) 0)
      (fun w : R => g • w) (refl_mul_self _ _)).trans ?_
    erw [card_fixed_refl_zero m]
    rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, hf1, hf2]
  · have hj : ∃ j : ZMod (n + 1), (1 : ZMod (n + 1)) - 2 * j = i := by
      by_cases hk : Even (n + 1)
      · have hodd : ¬ Even (ZMod.val i) := fun h => hc ⟨hk, h⟩
        obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.1 hodd
        refine ⟨-(q : ZMod (n + 1)), ?_⟩
        rw [← ZMod.natCast_zmod_val i, hq]
        push_cast
        ring
      · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hk
        refine ⟨((m + 1 : ℕ) : ZMod (n + 1)) * (1 - i), ?_⟩
        have h2 : (2 : ZMod (n + 1)) * ((m + 1 : ℕ) : ZMod (n + 1)) = 1 := by
          have e : 2 * (m + 1) = n + 1 + 1 := by omega
          have h0 : (n : ZMod (n + 1)) + 1 = 0 := by exact_mod_cast ZMod.natCast_self (n + 1)
          have := congrArg (fun t : ℕ => (t : ZMod (n + 1))) e
          simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at this
          rw [Nat.cast_add, Nat.cast_one, this, h0, zero_add]
        rw [← mul_assoc, h2, one_mul]
        ring
    obtain ⟨j, hj⟩ := hj
    have hi : refl (n + 1) i = Equiv.addRight j * refl (n + 1) 1 * (Equiv.addRight j)⁻¹ := by
      rw [refl_conj, hj]
    rw [hi]
    refine (card_semiconj_conj (ι := Fin (n + 1)) (τ := refl (n + 1) 1)
      (f := fun w : R => g • w) (Equiv.addRight j)).trans ?_
    rw [refl_one_eq_rev, card_semiconj_rev, hf1, hf2]

/-- **Fixed chains of a rotation**, in the bracelet spec. -/
lemma card_fix_rot (n : ℕ) (g : (braceletSpec n).P × (braceletSpec n).K) (a : ZMod (n + 1))
    (hg : g.2.1 = DihedralGroup.r a) :
    Nat.card {c : (braceletSpec n).Chain (n + 1) //
        c ∈ (allRows n (DihedralGroup (n + 1)) (MonoidHom.id _)).chains (n + 1) ∧ g • c = c} =
      (if g.2.2 ^ addOrderOf a = 1 then 2 else 0) ^ ((n + 1) / addOrderOf a) := by
  have hL : ∀ x, minimalPeriod ((braceletSpec n).layerAct (n + 1) g.2) x = addOrderOf a :=
    fun x => by
      rw [bracelet_layerAct, hg]
      exact minimalPeriod_add a x
  rw [ProductSpec.card_fixed_chains]
  refine (prod_cycles_of_period_eq _ hL (fun m => Nat.card {w : allRows n _ (MonoidHom.id _) //
    (g ^ m) • w = w})).trans ?_
  rw [card_fixedRows, Nat.card_eq_fintype_card, Fintype.card_fin, Prod.pow_snd]
  rfl

/-- Both colour choices of one reflection contribute `2^(k/2 + 1)`, for
either parity of `k`. -/
lemma refl_colour_sum (n : ℕ) (c : Prop) [Decidable c] (hc : c → Even (n + 1)) :
    ∑ s : Multiplicative (ZMod 2),
      (if c then colourFix s ^ 2 * 2 ^ ((n + 1 - 2) / 2)
        else 2 ^ ((n + 1) / 2) * colourFix s ^ ((n + 1) % 2)) = 2 ^ ((n + 1) / 2 + 1) := by
  rw [show (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Z2.v} from by decide,
    Finset.sum_pair (by decide)]
  simp only [colourFix, ↓reduceIte, show ¬ (Z2.v = 1) from by decide]
  by_cases h : c
  · obtain ⟨r, hr⟩ := hc h
    simp only [h, ↓reduceIte]
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    rw [show (n + 1 - 2) / 2 = t by omega, show (n + 1) / 2 = t + 1 by omega]
    ring
  · simp only [h, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with h2 | h2
    · rw [h2]
      ring
    · rw [h2]
      ring

instance (n : ℕ) : Subsingleton (braceletSpec n).P :=
  inferInstanceAs (Subsingleton (Equiv.Perm (Fin 1)))

/-- **Binary bracelets of length `k = n + 1`, colours interchangeable
(OEIS A000011), for every `k`**:
`4k · B(k) = Σ_{d ∣ k} φ(d) (2^(k/d) + [d even] 2^(k/d)) + k · 2^(k/2 + 1)`.
The first sum is the rotations (as for necklaces); each of the `k`
reflections contributes `2^(k/2 + 1)`. -/
theorem bracelets_closed (n : ℕ) :
    bracelets n * (4 * (n + 1)) =
      (∑ d ∈ (n + 1).divisors,
        Nat.totient d * (2 ^ ((n + 1) / d) + if Even d then 2 ^ ((n + 1) / d) else 0)) +
      (n + 1) * 2 ^ ((n + 1) / 2 + 1) := by
  have h := ProductSpec.burnside_fixed (allRows n (DihedralGroup (n + 1)) (MonoidHom.id _))
    (k := n + 1)
  have hG : Nat.card ((braceletSpec n).P × (braceletSpec n).K) = 4 * (n + 1) := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (Equiv.Perm (Fin 1) × (DihedralGroup (n + 1) ×
      Multiplicative (ZMod 2))) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      DihedralGroup.card, Fintype.card_multiplicative, ZMod.card, Nat.factorial_one]
    ring
  rw [hG] at h
  rw [bracelets, h, Fintype.sum_prod_type, Fintype.sum_subsingleton _ (1 : (braceletSpec n).P)]
  change ∑ t : DihedralGroup (n + 1) × Multiplicative (ZMod 2),
      Nat.card {c : (braceletSpec n).Chain (n + 1) //
        c ∈ (allRows n (DihedralGroup (n + 1)) (MonoidHom.id _)).chains (n + 1) ∧
          (((1 : (braceletSpec n).P), t) : (braceletSpec n).P × (braceletSpec n).K) • c = c} = _
  rw [Fintype.sum_prod_type]
  rw [← Fintype.sum_equiv DihedralGroup.equivSum.symm _ _ fun _ => rfl, Fintype.sum_sum_type]
  congr 1
  · simp only [DihedralGroup.equivSum_symm_apply]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ =>
      card_fix_rot n ((1 : (braceletSpec n).P), (DihedralGroup.r a, s)) a rfl]
    rw [Finset.sum_congr rfl fun a _ => sum_colour _ _ (addOrderOf_pos _) (by
      simpa [ZMod.card] using addOrderOf_dvd_card (x := a)) (Nat.succ_pos n)]
    exact sum_addOrderOf (n + 1)
      (fun d => 2 ^ ((n + 1) / d) + if Even d then 2 ^ ((n + 1) / d) else 0)
  · simp only [DihedralGroup.equivSum_symm_apply]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
      card_fix_refl n ((1 : (braceletSpec n).P), (DihedralGroup.sr i, s)) i rfl]
    rw [Finset.sum_congr rfl fun i _ => refl_colour_sum n _ fun h => h.1, Finset.sum_const,
      Finset.card_univ, ZMod.card, smul_eq_mul]

/-- Cross-check with the kernel enumeration of `Test/Necklaces.lean`: the
closed form at `k = 8` gives the `18` bracelets counted directly. -/
example : bracelets 7 = 18 := by
  have h : bracelets 7 * (4 * (7 + 1)) = 576 := (bracelets_closed 7).trans (by decide)
  omega

/-- info: 'Strata.Test.Necklaces.bracelets_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bracelets_closed

end Bracelets

end Strata.Test.Necklaces
