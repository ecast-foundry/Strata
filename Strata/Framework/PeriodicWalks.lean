module

public import Strata.Framework.HalfWalks
public import Strata.Framework.Walks
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Periodic sequences: twisted blocks and reflections

A periodic stack is a sequence `e : ℤ → Y` with `e (n + k) = e n`; it is
**chained** for `A` when `A (e n) (e (n + 1))` for every `n` (`ZChained`).
This file reduces the two kinds of symmetric periodic sequences to finite
data (ADR-0019, phase 2):

- **Twisted blocks** (`twistedEquiv`): a chained sequence with
  `e (n + D) = τ (e n)` is a block of `D` terms, chained, whose last term
  is related to the image of the first: `A (b (D - 1)) (τ (b 0))`.
- **Reflections**: a periodic chained sequence with `e (-n - 1) = h (e n)`
  is an open chain of `k` terms that intertwines the reversal with `h`, with
  `A (h (d 0)) (d 0)` (`reflEquiv1`); with `e (-n) = h (e n)` it is an open
  chain of `k + 1` terms with `h (d 0) = d 0` (`reflEquiv0`). The axis of
  any reflection is moved to one of these two by a shift (`reflShift`,
  `reflPeriod`, `reflMove`).

Through the lower half (`HalfWalks.lean`) the three cases of a reflection
are walks in the points fixed by `h²` (`card_refl_vertex_vertex`,
`card_refl_vertex_edge`, `card_refl_edge_edge`).
-/

@[expose] public section

namespace Strata.Framework

open Function

variable {Y : Type*} (A : Y → Y → Prop)

/-- `e` is **chained**: every term is related to the next. -/
def ZChained (e : ℤ → Y) : Prop := ∀ n, A (e n) (e (n + 1))

/-! ## Integer division -/

lemma divmod_of {D n R Q : ℤ} (hD : 0 < D) (h : R + D * Q = n) (h0 : 0 ≤ R) (h1 : R < D) :
    n / D = Q ∧ n % D = R :=
  (Int.ediv_emod_unique hD).2 ⟨h, h0, h1⟩

/-- The residue of `n` modulo `D`, as an index. -/
def idx (D : ℕ) (hD : 0 < D) (n : ℤ) : Fin D :=
  ⟨(n % D).toNat, by
    have := Int.emod_lt_of_pos n (show (0 : ℤ) < D by omega)
    have := Int.emod_nonneg n (show (D : ℤ) ≠ 0 by omega)
    omega⟩

lemma idx_of {D : ℕ} (hD : 0 < D) {n R Q : ℤ} (h : R + D * Q = n) (h0 : 0 ≤ R) (h1 : R < D) :
    idx D hD n = ⟨R.toNat, by omega⟩ := by
  apply Fin.ext
  simp only [idx, (divmod_of (by omega) h h0 h1).2]

/-! ## Twisted blocks -/

section Twisted

variable (τ : Equiv.Perm Y)

/-- `e (r + D Q) = τ^Q (e r)` when `e (n + D) = τ (e n)`. -/
lemma twisted_mul (D : ℤ) (e : ℤ → Y) (he : ∀ n, e (n + D) = τ (e n)) (Q r : ℤ) :
    e (r + D * Q) = (τ ^ Q) (e r) := by
  induction Q using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show r + D * ((i : ℤ) + 1) = (r + D * i) + D by ring, he, ih,
      show (i : ℤ) + 1 = 1 + i by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  | pred i ih =>
    have h := he (r + D * (-(i : ℤ) - 1))
    rw [show r + D * (-(i : ℤ) - 1) + D = r + D * (-(i : ℤ)) by ring, ih] at h
    rw [show τ ^ (-(i : ℤ) - 1) = τ⁻¹ * τ ^ (-(i : ℤ)) by
        rw [← zpow_neg_one, ← zpow_add]; congr 1; ring,
      Equiv.Perm.mul_apply, h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- A relation invariant under `τ` is invariant under its powers. -/
lemma rel_zpow (hτ : ∀ x y, A x y ↔ A (τ x) (τ y)) (Q : ℤ) (x y : Y) :
    A x y ↔ A ((τ ^ Q) x) ((τ ^ Q) y) := by
  induction Q using Int.induction_on generalizing x y with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ, ih]
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih,
      hτ (τ⁻¹ x), Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable (D : ℕ) (hD : 0 < D)

/-- The sequence of a block: `e (R + D Q) = τ^Q (b R)`. -/
def extend (b : Fin D → Y) (n : ℤ) : Y := (τ ^ (n / (D : ℤ))) (b (idx D hD n))

lemma extend_eq (b : Fin D → Y) {n R Q : ℤ} (h : R + D * Q = n) (h0 : 0 ≤ R) (h1 : R < D) :
    extend τ D hD b n = (τ ^ Q) (b ⟨R.toNat, by omega⟩) := by
  rw [extend, (divmod_of (by omega) h h0 h1).1, idx_of hD h h0 h1]

/-- **Twisted blocks**: a chained sequence with `e (n + D) = τ (e n)` is a
chained block of `D` terms whose last term is related to `τ` of the first. -/
def twistedEquiv (hτ : ∀ x y, A x y ↔ A (τ x) (τ y)) :
    {e : ℤ → Y // (∀ n, e (n + D) = τ (e n)) ∧ ZChained A e} ≃
      {b : Fin D → Y // Chained A b ∧ A (b ⟨D - 1, by omega⟩) (τ (b ⟨0, hD⟩))} where
  toFun e := ⟨fun a => e.1 a, fun i j hij => by
      have h := e.2.2 i
      rwa [show ((i : ℕ) : ℤ) + 1 = ((j : ℕ) : ℤ) by omega] at h, by
      have h := e.2.2 ((D : ℤ) - 1)
      rwa [show (D : ℤ) - 1 + 1 = 0 + D by ring, e.2.1, show (D : ℤ) - 1 = ((D - 1 : ℕ) : ℤ) by
        omega] at h⟩
  invFun b := ⟨extend τ D hD b.1, fun n => by
      have h0 := Int.emod_nonneg n (show (D : ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < D by omega)
      have hn := Int.emod_add_mul_ediv n D
      rw [extend_eq τ D hD b.1 (show n % D + D * (n / D + 1) = n + D by linear_combination hn)
        h0 h1, extend_eq τ D hD b.1 hn h0 h1, zpow_add_one, ← (Commute.self_zpow τ _).eq,
        Equiv.Perm.mul_apply], by
      intro n
      have h0 := Int.emod_nonneg n (show (D : ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < D by omega)
      have hn := Int.emod_add_mul_ediv n D
      rw [extend_eq τ D hD b.1 hn h0 h1]
      by_cases hl : n % D + 1 < D
      · rw [extend_eq τ D hD b.1 (show n % D + 1 + D * (n / D) = n + 1 by linear_combination hn)
          (by omega) hl, ← rel_zpow A τ hτ]
        exact b.2.1 _ _ (by simp only; omega)
      · rw [extend_eq τ D hD b.1 (show 0 + D * (n / D + 1) = n + 1 by
          have : n % D = D - 1 := by omega
          linear_combination hn - this) (le_refl _) (by omega), zpow_add_one,
          Equiv.Perm.mul_apply, ← rel_zpow A τ hτ]
        have e1 : (⟨(n % D).toNat, by omega⟩ : Fin D) = ⟨D - 1, by omega⟩ := Fin.ext (by
          simp only; omega)
        rw [e1]
        exact b.2.2⟩
  left_inv e := by
    apply Subtype.ext
    funext n
    show extend τ D hD (fun a => e.1 a) n = e.1 n
    have h0 := Int.emod_nonneg n (show (D : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < D by omega)
    have hn := Int.emod_add_mul_ediv n D
    rw [extend_eq τ D hD _ hn h0 h1]
    have key := twisted_mul τ D e.1 e.2.1 (n / D) (n % D)
    rw [hn] at key
    rw [key]
    exact congrArg (fun m => (τ ^ (n / (D : ℤ))) (e.1 m)) (Int.toNat_of_nonneg h0)
  right_inv b := by
    apply Subtype.ext
    funext a
    show extend τ D hD b.1 ((a : ℕ) : ℤ) = b.1 a
    rw [extend_eq τ D hD b.1 (show ((a : ℕ) : ℤ) + D * 0 = (a : ℕ) by ring) (by omega)
      (by omega), zpow_zero]
    rfl

end Twisted

/-! ## Reflections -/

section Reflect

variable (h : Y → Y) (k : ℕ) (hk : 0 < k)

lemma periodic_mul (e : ℤ → Y) (he : ∀ n, e (n + k) = e n) (Q r : ℤ) :
    e (r + k * Q) = e r := by
  have := twisted_mul (1 : Equiv.Perm Y) k e (fun n => he n) Q r
  simpa using this

/-- The sequence of an open chain read modulo `k`. -/
def fold (d : ℕ → Y) (n : ℤ) : Y := d (n % (k : ℤ)).toNat

lemma fold_eq (d : ℕ → Y) {n R Q : ℤ} (hq : R + k * Q = n) (h0 : 0 ≤ R) (h1 : R < k) :
    fold k d n = d R.toNat := by
  rw [fold, (divmod_of (by omega) hq h0 h1).2]

/-- **Reflection through an edge**: a periodic chained sequence with
`e (-n - 1) = h (e n)` is an open chain of `k` terms intertwining the
reversal with `h`, with `A (h (d 0)) (d 0)` (the edge `{-1, 0}`). -/
def reflEquiv1 :
    {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - 1) = h (e n)) ∧ ZChained A e} ≃
      {d : Fin k → Y // Semiconj d Fin.revPerm h ∧ Chained A d ∧
        A (h (d ⟨0, hk⟩)) (d ⟨0, hk⟩)} where
  toFun e := ⟨fun i => e.1 i, fun i => by
      have := i.isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      rw [← e.2.2.1, ← e.2.1 (-((i : ℕ) : ℤ) - 1)]
      exact congrArg e.1 (by omega), fun i j hij => by
      have h := e.2.2.2 i
      rwa [show ((i : ℕ) : ℤ) + 1 = ((j : ℕ) : ℤ) by omega] at h, by
      have h1 := e.2.2.2 (-1)
      have h2 := e.2.2.1 0
      simp only [neg_zero, zero_sub, show (-1 : ℤ) + 1 = 0 by rfl] at h1 h2
      simp only [Nat.cast_zero]
      rwa [← h2]⟩
  invFun d := ⟨fold k (fun m => if hm : m < k then d.1 ⟨m, hm⟩ else d.1 ⟨0, hk⟩), fun n => by
      have h0 := Int.emod_nonneg n (show (k : ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < k by omega)
      have hn := Int.emod_add_mul_ediv n k
      rw [fold_eq k _ (show n % k + k * (n / k + 1) = n + k by linear_combination hn) h0 h1,
        fold_eq k _ hn h0 h1], fun n => by
      have h0 := Int.emod_nonneg n (show (k : ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < k by omega)
      have hn := Int.emod_add_mul_ediv n k
      rw [fold_eq k _ (show (k - 1 - n % k) + k * (-(n / k) - 1) = -n - 1 by
        linear_combination -hn) (by omega) (by omega), fold_eq k _ hn h0 h1,
        dite_eq_left (by omega), dite_eq_left (by omega)]
      have hs := d.2.1 ⟨(n % k).toNat, by omega⟩
      simp only [Fin.revPerm_apply] at hs
      rw [← hs]
      exact congrArg d.1 (Fin.ext (by simp only [Fin.val_rev]; omega)), fun n => by
      have h0 := Int.emod_nonneg n (show (k : ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < k by omega)
      have hn := Int.emod_add_mul_ediv n k
      rw [fold_eq k _ hn h0 h1, dite_eq_left (by omega)]
      by_cases hl : n % k + 1 < k
      · rw [fold_eq k _ (show n % k + 1 + k * (n / k) = n + 1 by linear_combination hn)
          (by omega) hl, dite_eq_left (by omega)]
        exact d.2.2.1 _ _ (by simp only; omega)
      · rw [fold_eq k _ (show 0 + k * (n / k + 1) = n + 1 by
          have : n % k = k - 1 := by omega
          linear_combination hn - this) (le_refl _) (by omega), dite_eq_left (by omega)]
        have hs := d.2.1 ⟨0, hk⟩
        simp only [Fin.revPerm_apply] at hs
        have e1 : (⟨(n % k).toNat, by omega⟩ : Fin k) = Fin.rev ⟨0, hk⟩ := Fin.ext (by
          simp only [Fin.val_rev]; omega)
        rw [e1, hs]
        exact d.2.2.2⟩
  left_inv e := by
    apply Subtype.ext
    funext n
    dsimp only
    have h0 := Int.emod_nonneg n (show (k : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < k by omega)
    have hn := Int.emod_add_mul_ediv n k
    rw [fold_eq k _ hn h0 h1, dite_eq_left (by omega)]
    have key := periodic_mul k e.1 e.2.1 (n / k) (n % k)
    rw [hn] at key
    rw [key]
    exact congrArg e.1 (Int.toNat_of_nonneg h0)
  right_inv d := by
    apply Subtype.ext
    funext i
    dsimp only
    rw [fold_eq k _ (show ((i : ℕ) : ℤ) + k * 0 = (i : ℕ) by ring) (by omega) (by omega),
      dite_eq_left (by omega)]
    rfl

/-- **Reflection through a term**: a periodic chained sequence with
`e (-n) = h (e n)` is an open chain of `k + 1` terms (from `0` to `k`)
intertwining the reversal with `h`, with `h (d 0) = d 0`. -/
def reflEquiv0 :
    {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n) = h (e n)) ∧ ZChained A e} ≃
      {d : Fin (k + 1) → Y // Semiconj d Fin.revPerm h ∧ Chained A d ∧
        h (d 0) = d 0} where
  toFun e := ⟨fun i => e.1 i, fun i => by
      have := i.isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      rw [← e.2.2.1, ← e.2.1 (-((i : ℕ) : ℤ))]
      exact congrArg e.1 (by omega), fun i j hij => by
      have h := e.2.2.2 i
      rwa [show ((i : ℕ) : ℤ) + 1 = ((j : ℕ) : ℤ) by omega] at h, by
      have h2 := e.2.2.1 0
      simp only [neg_zero] at h2
      simp only [Fin.val_zero, Nat.cast_zero]
      exact h2.symm⟩
  invFun d := ⟨fold k (fun m => if hm : m < k + 1 then d.1 ⟨m, hm⟩ else d.1 0), fun n => by
      have h0 := Int.emod_nonneg n (show (k : ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < k by omega)
      have hn := Int.emod_add_mul_ediv n k
      rw [fold_eq k _ (show n % k + k * (n / k + 1) = n + k by linear_combination hn) h0 h1,
        fold_eq k _ hn h0 h1], fun n => by
      have h0 := Int.emod_nonneg n (show (k : ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < k by omega)
      have hn := Int.emod_add_mul_ediv n k
      rw [fold_eq k _ hn h0 h1, dite_eq_left (by omega)]
      by_cases hz : n % k = 0
      · rw [fold_eq k _ (show 0 + k * (-(n / k)) = -n by linear_combination -hn + hz)
          (le_refl _) (by omega), dite_eq_left (by omega)]
        have e1 : (⟨(n % k).toNat, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp; omega)
        rw [e1]
        exact d.2.2.2.symm
      · rw [fold_eq k _ (show (k - n % k) + k * (-(n / k) - 1) = -n by
          linear_combination -hn) (by omega) (by omega), dite_eq_left (by omega)]
        have hs := d.2.1 ⟨(n % k).toNat, by omega⟩
        simp only [Fin.revPerm_apply] at hs
        rw [← hs]
        exact congrArg d.1 (Fin.ext (by simp only [Fin.val_rev]; omega)), fun n => by
      have h0 := Int.emod_nonneg n (show (k : ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < k by omega)
      have hn := Int.emod_add_mul_ediv n k
      rw [fold_eq k _ hn h0 h1, dite_eq_left (by omega)]
      by_cases hl : n % k + 1 < k
      · rw [fold_eq k _ (show n % k + 1 + k * (n / k) = n + 1 by linear_combination hn)
          (by omega) hl, dite_eq_left (by omega)]
        exact d.2.2.1 _ _ (by simp only; omega)
      · rw [fold_eq k _ (show 0 + k * (n / k + 1) = n + 1 by
          have : n % k = k - 1 := by omega
          linear_combination hn - this) (le_refl _) (by omega), dite_eq_left (by omega)]
        have hs := d.2.1 0
        simp only [Fin.revPerm_apply, Fin.rev_zero] at hs
        have hk' : d.1 (Fin.last k) = d.1 ⟨(0 : ℤ).toNat, by omega⟩ := by
          rw [hs, d.2.2.2]
          rfl
        rw [← hk']
        exact d.2.2.1 _ _ (by simp only [Fin.val_last]; omega)⟩
  left_inv e := by
    apply Subtype.ext
    funext n
    dsimp only
    have h0 := Int.emod_nonneg n (show (k : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < k by omega)
    have hn := Int.emod_add_mul_ediv n k
    rw [fold_eq k _ hn h0 h1, dite_eq_left (by omega)]
    have key := periodic_mul k e.1 e.2.1 (n / k) (n % k)
    rw [hn] at key
    rw [key]
    exact congrArg e.1 (Int.toNat_of_nonneg h0)
  right_inv d := by
    apply Subtype.ext
    funext i
    dsimp only
    by_cases hi : (i : ℕ) < k
    · rw [fold_eq k _ (show ((i : ℕ) : ℤ) + k * 0 = (i : ℕ) by ring) (by omega) (by omega),
        dite_eq_left (by omega)]
      rfl
    · have hik : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hik
      rw [Fin.val_last, fold_eq k _ (show (0 : ℤ) + k * 1 = (k : ℕ) by ring) (le_refl _) (by omega),
        dite_eq_left (by omega)]
      have hs := d.2.1 0
      simp only [Fin.revPerm_apply, Fin.rev_zero] at hs
      rw [hs, d.2.2.2]
      rfl

/-- **Moving the axis**: shifting by `t` moves the reflection `n ↦ -n - s`
to `n ↦ -n - (s + 2t)`. -/
def reflShift (s t : ℤ) :
    {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - s) = h (e n)) ∧ ZChained A e} ≃
      {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - (s + 2 * t)) = h (e n)) ∧
        ZChained A e} where
  toFun e := ⟨fun n => e.1 (n + t), fun n => by
      simp only
      rw [show n + k + t = n + t + k by ring, e.2.1], fun n => by
      simp only
      rw [← e.2.2.1]
      exact congrArg e.1 (by ring), fun n => by
      simp only
      rw [show n + 1 + t = n + t + 1 by ring]
      exact e.2.2.2 _⟩
  invFun e := ⟨fun n => e.1 (n - t), fun n => by
      simp only
      rw [show n + k - t = n - t + k by ring, e.2.1], fun n => by
      simp only
      rw [← e.2.2.1]
      exact congrArg e.1 (by ring), fun n => by
      simp only
      rw [show n + 1 - t = n - t + 1 by ring]
      exact e.2.2.2 _⟩
  left_inv e := by
    apply Subtype.ext
    funext n
    simp
  right_inv e := by
    apply Subtype.ext
    funext n
    simp

/-- **Moving the axis by a period**: `n ↦ -n - s` and `n ↦ -n - (s + k)`
fix the same periodic sequences. -/
def reflPeriod (s : ℤ) :
    {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - s) = h (e n)) ∧ ZChained A e} ≃
      {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - (s + k)) = h (e n)) ∧
        ZChained A e} :=
  Equiv.subtypeEquivRight fun e => and_congr_right fun hp => and_congr_left fun _ => by
    refine forall_congr' fun n => ?_
    rw [show -n - s = -n - (s + k) + k by ring, hp]

/-- **Moving the axis by periods**: `n ↦ -n - s` and `n ↦ -n - (s + k j)`
fix the same periodic sequences. -/
def reflPeriodMul (s j : ℤ) :
    {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - s) = h (e n)) ∧ ZChained A e} ≃
      {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - (s + k * j)) = h (e n)) ∧
        ZChained A e} :=
  Equiv.subtypeEquivRight fun e => and_congr_right fun hp => and_congr_left fun _ => by
    refine forall_congr' fun n => ?_
    rw [show -n - s = -n - (s + k * j) + k * j by ring, periodic_mul k e hp]

/-- **Any axis**: when `s₀ = s + 2t + kj`, the reflections `n ↦ -n - s` and
`n ↦ -n - s₀` fix the same periodic sequences, up to a shift. -/
def reflMove (s s₀ t j : ℤ) (hs : s₀ = s + 2 * t + k * j) :
    {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - s) = h (e n)) ∧ ZChained A e} ≃
      {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - s₀) = h (e n)) ∧ ZChained A e} :=
  ((reflShift A h k s t).trans (reflPeriodMul A h k (s + 2 * t) j)).trans
    (Equiv.subtypeEquivRight fun e => by rw [hs])

end Reflect

/-! ## Adding a condition on the first term -/

/-- An equivalence of subtypes carries a further condition along. -/
def withStart {X Z : Type*} {p : X → Prop} {q : Z → Prop} (E : {x // p x} ≃ {z // q z})
    (S : X → Prop) (S' : Z → Prop) (hS : ∀ x : {x // p x}, S x.1 ↔ S' (E x).1) :
    {x // p x ∧ S x} ≃ {z // q z ∧ S' z} :=
  ((Equiv.subtypeSubtypeEquivSubtypeInter p S).symm.trans (Equiv.subtypeEquiv E hS)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter q S')

/-! ## Counting the fixed sequences of a reflection -/

section ReflCount

variable [Fintype Y] [DecidableEq Y] [DecidableRel A] (h : Y → Y)

open Classical in
/-- **Reflection through two terms** (`k = 2L`, axis `n ↦ -n`): walks of
length `L` in the points fixed by `h²`, from a point fixed by `h` to a point
fixed by `h`. -/
theorem card_refl_vertex_vertex (hB : ∀ x y, A x y → A (h y) (h x)) (L : ℕ) (hL : 0 < 2 * L) :
    Nat.card {e : ℤ → Y // (∀ n, e (n + (2 * L : ℕ)) = e n) ∧ (∀ n, e (-n) = h (e n)) ∧
        ZChained A e} =
      ∑ x : Fix2 h, if h x.1 = x.1 then walksTo (B2 h A) (fun y => h y.1 = y.1) L x else 0 := by
  have E1 := reflEquiv0 A h (2 * L) hL
  have E2 : {d : Fin (2 * L + 1) → Y // Semiconj d Fin.revPerm h ∧ Chained A d ∧ h (d 0) = d 0} ≃
      {d : Fin (2 * L + 1) → Y // (Semiconj d Fin.revPerm h ∧ Chained A d) ∧ h (d 0) = d 0} :=
    Equiv.subtypeEquivRight fun d => and_assoc.symm
  have E3 := withStart (revHalfOdd hB L) (fun d => h (d 0) = d 0)
    (fun e => h (e 0).1 = (e 0).1) fun d => Iff.rfl
  rw [Nat.card_congr ((E1.trans E2).trans E3), Nat.card_eq_fintype_card]
  have := card_chained_ends (B2 h A) L (fun x => h x.1 = x.1) (fun _ y => h y.1 = y.1)
  rw [← this]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => by tauto)

open Classical in
/-- **Reflection through a term and an edge** (`k = 2L + 1`, axis
`n ↦ -n`): walks of length `L` from a point fixed by `h` to a point `y`
with `A y (h y)`. -/
theorem card_refl_vertex_edge (hB : ∀ x y, A x y → A (h y) (h x)) (L : ℕ) :
    Nat.card {e : ℤ → Y // (∀ n, e (n + (2 * L + 1 : ℕ)) = e n) ∧
        (∀ n, e (-n) = h (e n)) ∧ ZChained A e} =
      ∑ x : Fix2 h, if h x.1 = x.1 then walksTo (B2 h A) (fun y => A y.1 (h y.1)) L x
        else 0 := by
  have E1 := reflEquiv0 A h (2 * L + 1) (by omega)
  have E2 : {d : Fin (2 * L + 1 + 1) → Y //
      Semiconj d Fin.revPerm h ∧ Chained A d ∧ h (d 0) = d 0} ≃
      {d : Fin (2 * (L + 1)) → Y // (Semiconj d Fin.revPerm h ∧ Chained A d) ∧
        h (d ⟨0, by omega⟩) = d ⟨0, by omega⟩} :=
    Equiv.subtypeEquivRight fun d => and_assoc.symm
  have E3 := withStart (revHalfEven hB (L + 1)) (fun d => h (d ⟨0, by omega⟩) = d ⟨0, by omega⟩)
    (fun e => h (e 0).1 = (e 0).1) fun d => Iff.rfl
  rw [Nat.card_congr ((E1.trans E2).trans E3), Nat.card_eq_fintype_card]
  have := card_chained_ends (B2 h A) L (fun x => h x.1 = x.1) (fun _ y => A y.1 (h y.1))
  rw [← this]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun e => ?_)
  have e1 : (⟨L + 1 - 1, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp)
  simp only [e1]
  exact ⟨fun ⟨⟨hc, hm⟩, hs⟩ => ⟨hc, hs, hm (by omega)⟩, fun ⟨hc, hs, hm⟩ => ⟨⟨hc, fun _ => hm⟩, hs⟩⟩

open Classical in
/-- **Reflection through two edges** (`k = 2 (L + 1)`, axis
`n ↦ -n - 1`): walks of length `L` from a point `x` with `A (h x) x` to a
point `y` with `A y (h y)`. -/
theorem card_refl_edge_edge (hB : ∀ x y, A x y → A (h y) (h x)) (L : ℕ) :
    Nat.card {e : ℤ → Y // (∀ n, e (n + (2 * (L + 1) : ℕ)) = e n) ∧
        (∀ n, e (-n - 1) = h (e n)) ∧ ZChained A e} =
      ∑ x : Fix2 h, if A (h x.1) x.1 then walksTo (B2 h A) (fun y => A y.1 (h y.1)) L x
        else 0 := by
  have E1 := reflEquiv1 A h (2 * (L + 1)) (by omega)
  have E2 : {d : Fin (2 * (L + 1)) → Y // Semiconj d Fin.revPerm h ∧ Chained A d ∧
      A (h (d ⟨0, by omega⟩)) (d ⟨0, by omega⟩)} ≃
      {d : Fin (2 * (L + 1)) → Y // (Semiconj d Fin.revPerm h ∧ Chained A d) ∧
        A (h (d ⟨0, by omega⟩)) (d ⟨0, by omega⟩)} :=
    Equiv.subtypeEquivRight fun d => and_assoc.symm
  have E3 := withStart (revHalfEven hB (L + 1))
    (fun d => A (h (d ⟨0, by omega⟩)) (d ⟨0, by omega⟩))
    (fun e => A (h (e 0).1) (e 0).1) fun d => Iff.rfl
  rw [Nat.card_congr ((E1.trans E2).trans E3), Nat.card_eq_fintype_card]
  have := card_chained_ends (B2 h A) L (fun x => A (h x.1) x.1) (fun _ y => A y.1 (h y.1))
  rw [← this]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun e => ?_)
  have e1 : (⟨L + 1 - 1, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp)
  simp only [e1]
  exact ⟨fun ⟨⟨hc, hm⟩, hs⟩ => ⟨hc, hs, hm (by omega)⟩, fun ⟨hc, hs, hm⟩ => ⟨⟨hc, fun _ => hm⟩, hs⟩⟩

end ReflCount

end Strata.Framework
