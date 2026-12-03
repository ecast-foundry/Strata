module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Walks: sequences whose consecutive terms are related

A sequence `d : Fin n → α` is **chained** for a relation `A` when
`A (d i) (d (i + 1))` for every `i` (`Chained`). The chained sequences of
length `n + 1` that start at `x` and end in a set `P` are counted by the
walks of length `n` from `x` into `P` in the graph of `A`, the entries of
the powers of its transfer matrix (`walksTo`, `sum_chained`). For the
relation `≠` (two consecutive terms differ) the count is explicit:
`|P| · (|α| − 1)ⁿ` walks of length `n` end in `P` (`sum_walksTo_of_ne`).

This is the combinatorial core of ADR-0019 (constraints between adjacent
layers); it knows nothing of groups.

## Main definitions

- `Chained A d`, `walksTo A P n x`.

## Main results

- **`sum_chained`**, `sum_chained_all`: chained sequences = walks.
- `card_chained`: the same, as a cardinality; `card_chained_ends`: with a
  start condition and an end condition depending on the start.
- **`sum_walksTo_of_ne`**: for `≠`, `Σ_x walksTo n x = |P| · (|α| − 1)ⁿ`.
- `walksTo_ne_point`, `sum_walksTo_ne_sets`, `sum_walksTo_ne_close`: walks
  of `Kₘ` between given points and sets, and closing a period.

## References

- [ADR-0019](../../docs/adr/0019-adjacency-constraints-transfer-matrices.md).
-/

@[expose] public section

namespace Strata.Framework

variable {α : Type*} (A : α → α → Prop)

/-- `d` is **chained** for `A`: every term is related to the next one. -/
def Chained {n : ℕ} (d : Fin n → α) : Prop := ∀ i j : Fin n, j.val = i.val + 1 → A (d i) (d j)

instance [DecidableRel A] {n : ℕ} (d : Fin n → α) : Decidable (Chained A d) := by
  unfold Chained
  infer_instance

/-- A sequence of one term is chained. -/
lemma chained_one (d : Fin 1 → α) : Chained A d := fun i j h => by
  have := j.isLt
  have := i.isLt
  omega

/-- **Chained, term by term**: `x :: d` is chained iff `A x (d 0)` and `d`
is chained. -/
lemma chained_cons {n : ℕ} (x : α) (d : Fin (n + 1) → α) :
    Chained A (Fin.cons x d : Fin (n + 2) → α) ↔ A x (d 0) ∧ Chained A d := by
  constructor
  · intro h
    refine ⟨?_, fun i j hij => ?_⟩
    · simpa using h 0 (Fin.succ 0) (by simp)
    · simpa using h i.succ j.succ (by simp [hij])
  · rintro ⟨h0, h⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      have hj : j = Fin.succ 0 := Fin.ext (by simp at hij; simp [hij])
      subst hj
      simpa using h0
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [Fin.cons_succ]
        exact h i j (by simp at hij; omega)

variable [Fintype α] [DecidableRel A] (P : α → Prop) [DecidablePred P]

/-- The walks of length `n` from `x` that end in `P`. -/
def walksTo : ℕ → α → ℕ
  | 0, x => if P x then 1 else 0
  | n + 1, x => ∑ y, if A x y then walksTo n y else 0

variable [DecidableEq α]

/-- **Chained sequences are walks**: the chained sequences of length
`n + 1` from `x` ending in `P` are the walks of length `n` from `x` into
`P`. -/
theorem sum_chained (n : ℕ) (x : α) :
    (∑ d : Fin (n + 1) → α,
        if Chained A d ∧ d 0 = x ∧ P (d (Fin.last n)) then 1 else 0) = walksTo A P n x := by
  induction n generalizing x with
  | zero =>
    rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) α).symm (fun a =>
      if Chained A (fun _ : Fin 1 => a) ∧ a = x ∧ P a then 1 else 0) _ (fun _ => rfl)]
    simp only [chained_one, true_and, walksTo]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    split_ifs with hx
    · rw [Finset.card_eq_one]
      exact ⟨x, by ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hx⟩⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro a - ⟨rfl, ha⟩
      exact hx ha
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => α) (fun p => if Chained A
      (Fin.cons p.1 p.2 : Fin (n + 2) → α) ∧ p.1 = x ∧ P (p.2 (Fin.last n)) then 1 else 0) _
      (fun p => by simp [Fin.consEquiv, Fin.last]; rfl)]
    rw [Fintype.sum_prod_type]
    simp only [chained_cons]
    have h1 : ∀ d : Fin (n + 1) → α, (if A x (d 0) ∧ Chained A d ∧ P (d (Fin.last n))
        then 1 else 0) = ∑ y, if A x y then
          (if Chained A d ∧ d 0 = y ∧ P (d (Fin.last n)) then 1 else 0) else 0 := by
      intro d
      rw [Finset.sum_eq_single (d 0)]
      · by_cases ha : A x (d 0) <;> simp [ha]
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    calc (∑ a, ∑ d : Fin (n + 1) → α, if (A a (d 0) ∧ Chained A d) ∧ a = x ∧
          P (d (Fin.last n)) then 1 else 0)
        = ∑ d : Fin (n + 1) → α, if A x (d 0) ∧ Chained A d ∧ P (d (Fin.last n)) then 1 else 0 := by
          rw [Finset.sum_eq_single x]
          · refine Finset.sum_congr rfl fun d _ => ?_
            exact if_congr (by tauto) rfl rfl
          · intro a _ ha
            exact Finset.sum_eq_zero fun d _ => ite_eq_right (by tauto)
          · simp
      _ = ∑ y, if A x y then walksTo A P n y else 0 := by
          simp only [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs with hy
          · exact ih y
          · simp
      _ = walksTo A P (n + 1) x := rfl

/-- All chained sequences of length `n + 1` ending in `P`. -/
theorem sum_chained_all (n : ℕ) :
    (∑ d : Fin (n + 1) → α, if Chained A d ∧ P (d (Fin.last n)) then 1 else 0) =
      ∑ x, walksTo A P n x := by
  rw [← Finset.sum_congr rfl fun x _ => sum_chained A P n x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single (d 0)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- The chained sequences of length `n + 1` ending in `P`, as a cardinality. -/
theorem card_chained (n : ℕ) :
    Fintype.card {d : Fin (n + 1) → α // Chained A d ∧ P (d (Fin.last n))} =
      ∑ x, walksTo A P n x := by
  rw [Fintype.card_subtype, Finset.card_filter, sum_chained_all]

/-- **Chained sequences with conditions at both ends**: a start condition
`S` and an end condition `E x` that may depend on the start `x`. -/
theorem card_chained_ends (n : ℕ) (S : α → Prop) [DecidablePred S] (E : α → α → Prop)
    [∀ x, DecidablePred (E x)] :
    Fintype.card {d : Fin (n + 1) → α // Chained A d ∧ S (d 0) ∧ E (d 0) (d (Fin.last n))} =
      ∑ x, if S x then walksTo A (E x) n x else 0 := by
  rw [Fintype.card_subtype, Finset.card_filter]
  have h : ∀ d : Fin (n + 1) → α, (if Chained A d ∧ S (d 0) ∧ E (d 0) (d (Fin.last n))
      then 1 else 0) = ∑ x, if S x then
        (if Chained A d ∧ d 0 = x ∧ E x (d (Fin.last n)) then 1 else 0) else 0 := by
    intro d
    rw [Finset.sum_eq_single (d 0)]
    · by_cases hs : S (d 0) <;> simp [hs]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  rw [Finset.sum_congr rfl fun d _ => h d, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · exact sum_chained A (E x) n x
  · simp

/-- **Walks with distinct consecutive terms**: when `A x y ↔ x ≠ y`,
`|P| · (|α| − 1)ⁿ` walks of length `n` end in `P`. -/
theorem sum_walksTo_of_ne (hA : ∀ x y, A x y ↔ x ≠ y) (n : ℕ) :
    ∑ x, walksTo A P n x = (Finset.univ.filter P).card * (Fintype.card α - 1) ^ n := by
  induction n with
  | zero =>
    simp [walksTo, Finset.sum_boole]
  | succ n ih =>
    simp only [walksTo]
    rw [Finset.sum_comm]
    have h : ∀ y : α, (∑ x : α, if A x y then walksTo A P n y else 0) =
        (Fintype.card α - 1) * walksTo A P n y := by
      intro y
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      congr 1
      rw [Finset.filter_congr (fun x _ => hA x y), Finset.filter_ne' Finset.univ y,
        Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    rw [Finset.sum_congr rfl fun y _ => h y, ← Finset.mul_sum, ih, pow_succ]
    ac_rfl

omit [DecidableEq α] in
/-- Walk counts depend only on the relation and the end set, not on how
they are written. -/
lemma walksTo_congr {A' : α → α → Prop} [DecidableRel A'] {P' : α → Prop} [DecidablePred P']
    (hA : ∀ x y, A x y ↔ A' x y) (hP : ∀ y, P y ↔ P' y) (n : ℕ) (x : α) :
    walksTo A P n x = walksTo A' P' n x := by
  induction n generalizing x with
  | zero => simp only [walksTo]; exact if_congr (hP x) rfl rfl
  | succ n ih =>
    simp only [walksTo]
    exact Finset.sum_congr rfl fun y _ => if_congr (hA x y) (ih y) rfl

/-! ## Walks between two given terms, for `≠` -/

/-- The common part of the walk counts of `Kₘ` (`walksTo_ne_point`):
`g 0 = 0`, `g (L + 1) = (m - 1)^L - g L`; `m g L = (m - 1)^L - (-1)^L`. -/
def gW (m : ℤ) : ℕ → ℤ
  | 0 => 0
  | L + 1 => (m - 1) ^ L - gW m L

lemma mul_gW (m : ℤ) (L : ℕ) : m * gW m L = (m - 1) ^ L - (-1) ^ L := by
  induction L with
  | zero => simp [gW]
  | succ L ih =>
    rw [gW, mul_sub, ih]
    ring

omit [DecidableEq α] in
/-- **Linearity in the end set**: walks into `P` are the sum of walks to
each point of `P`. -/
lemma walksTo_eq_sum [DecidableEq α] (n : ℕ) (x : α) :
    walksTo A P n x = ∑ y, if P y then walksTo A (· = y) n x else 0 := by
  induction n generalizing x with
  | zero =>
    simp only [walksTo]
    rw [Finset.sum_eq_single x]
    · by_cases hx : P x <;> simp [hx]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  | succ n ih =>
    simp only [walksTo]
    simp_rw [ih]
    rw [show (∑ z, if A x z then ∑ y, (if P y then walksTo A (· = y) n z else 0) else 0) =
        ∑ z, ∑ y, (if A x z then (if P y then walksTo A (· = y) n z else 0) else 0) from
      Finset.sum_congr rfl fun z _ => by split_ifs <;> simp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    · simp

variable {A} (hne : ∀ x y, A x y ↔ x ≠ y)
include hne

/-- **Walks between two points of `Kₘ`**: `g L + (-1)^L [x = y]`. -/
theorem walksTo_ne_point (L : ℕ) (x y : α) :
    (walksTo A (· = y) L x : ℤ) = gW (Fintype.card α) L + (-1) ^ L * if x = y then 1 else 0 := by
  induction L generalizing x with
  | zero => simp [walksTo, gW]
  | succ L ih =>
    have htot := sum_walksTo_of_ne A (· = y) hne L
    simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
      one_mul] at htot
    have hsplit : (walksTo A (· = y) (L + 1) x : ℤ) =
        (∑ z, (walksTo A (· = y) L z : ℤ)) - walksTo A (· = y) L x := by
      simp only [walksTo]
      push_cast
      rw [Finset.sum_congr rfl fun z _ => (by by_cases h : z = x <;> simp [h, hne, Ne.symm] :
          (if A x z then (walksTo A (· = y) L z : ℤ) else 0) =
            (walksTo A (· = y) L z : ℤ) - if z = x then (walksTo A (· = y) L z : ℤ) else 0),
        Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit, ← Nat.cast_sum, htot, ih, gW]
    push_cast
    rw [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨x⟩)]
    push_cast
    ring

/-- **Walks between two sets of `Kₘ`**: from the points of `S`, ending in
`E`, `|S| |E| g L + (-1)^L |S ∩ E|`. -/
theorem sum_walksTo_ne_sets (S : α → Prop) [DecidablePred S] (L : ℕ) :
    (∑ x, if S x then (walksTo A P L x : ℤ) else 0) =
      (Finset.univ.filter S).card * (Finset.univ.filter P).card * gW (Fintype.card α) L +
        (-1) ^ L * (Finset.univ.filter fun x => S x ∧ P x).card := by
  have hx : ∀ x, (if S x then (walksTo A P L x : ℤ) else 0) =
      (if S x then 1 else 0) * ((Finset.univ.filter P).card * gW (Fintype.card α) L) +
        (-1) ^ L * (if S x ∧ P x then 1 else 0) := by
    intro x
    rw [walksTo_eq_sum A P, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_zero, walksTo_ne_point hne]
    by_cases hs : S x
    · simp only [hs, ↓reduceIte, true_and, one_mul]
      rw [Finset.sum_congr rfl fun y _ => (by
          by_cases hp : P y <;> by_cases hxy : x = y <;> simp [hp, hxy] :
          (if P y then gW (Fintype.card α) L + (-1) ^ L * (if x = y then (1 : ℤ) else 0) else 0) =
            (if P y then 1 else 0) * gW (Fintype.card α) L +
              (-1) ^ L * (if x = y ∧ P y then 1 else 0)),
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp
    · simp [hs]
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
  ring

/-- **Closing a period in `Kₘ`**: walks of length `L` from each `x` that end
anywhere but at `σ x`: `(m - 1)^(L+1) + (-1)^L (1 - #{x | σ x = x})`. -/
theorem sum_walksTo_ne_close (σ : α → α) (L : ℕ) :
    (∑ x, (walksTo A (fun y => y ≠ σ x) L x : ℤ)) =
      (Fintype.card α - 1) ^ (L + 1) +
        (-1) ^ L * (1 - (Finset.univ.filter fun x => σ x = x).card) := by
  have hm := mul_gW (Fintype.card α : ℤ) L
  have hrow : ∀ x, (∑ y, (walksTo A (· = y) L x : ℤ)) =
      Fintype.card α * gW (Fintype.card α) L + (-1) ^ L := by
    intro x
    simp only [walksTo_ne_point hne, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
  have h1 : ∀ x, (walksTo A (fun y => y ≠ σ x) L x : ℤ) =
      Fintype.card α * gW (Fintype.card α) L + (-1) ^ L -
        (gW (Fintype.card α) L + (-1) ^ L * if x = σ x then 1 else 0) := by
    intro x
    rw [walksTo_eq_sum A, Nat.cast_sum, ← hrow x, ← walksTo_ne_point hne,
      Finset.sum_congr rfl fun y _ => (by by_cases h : y = σ x <;> simp [h] :
        ((if y ≠ σ x then walksTo A (· = y) L x else 0 : ℕ) : ℤ) =
          (walksTo A (· = y) L x : ℤ) - if y = σ x then (walksTo A (· = y) L x : ℤ) else 0),
      Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  have hF : (Finset.univ.filter fun x => σ x = x) = Finset.univ.filter fun x => x = σ x :=
    Finset.filter_congr fun x _ => eq_comm
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hF, Finset.sum_boole]
  linear_combination ((Fintype.card α : ℤ) - 1) * hm

end Strata.Framework
