module

public import ColumnarGSets.Core.Chain
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Basic

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}

/-! ### Comparación lexicográfica sobre `Fin n → A` -/

def piLexLe [LinearOrder A] : ∀ {n : ℕ}, (Fin n → A) → (Fin n → A) → Bool
  | 0, _, _ => true
  | m + 1, a, b =>
    if a 0 < b 0 then true
    else if b 0 < a 0 then false
    else piLexLe (fun (i : Fin m) => a i.succ) (fun (i : Fin m) => b i.succ)

lemma piLexLe_refl [LinearOrder A] {n : ℕ} (a : Fin n → A) :
    piLexLe a a = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold piLexLe
    have h1 : ¬ a 0 < a 0 := lt_irrefl _
    rw [ite_eq_right h1, ite_eq_right h1]
    exact ih (fun i => a i.succ)

lemma piLexLe_antisymm [LinearOrder A] {n : ℕ} {a b : Fin n → A}
    (hab : piLexLe a b = true) (hba : piLexLe b a = true) : a = b := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    unfold piLexLe at hab hba
    by_cases h1 : a 0 < b 0
    · rw [ite_eq_left h1] at hab
      rw [ite_eq_right (lt_asymm h1), ite_eq_left h1] at hba
      exact absurd hba (by decide)
    · by_cases h2 : b 0 < a 0
      · rw [ite_eq_right h1, ite_eq_left h2] at hab
        exact absurd hab (by decide)
      · rw [ite_eq_right h1, ite_eq_right h2] at hab hba
        have h0 : a 0 = b 0 := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        have hsucc : (fun i : Fin m => a i.succ) = (fun i : Fin m => b i.succ) :=
          ih hab hba
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun hsucc j

lemma piLexLe_total [LinearOrder A] {n : ℕ} (a b : Fin n → A) :
    piLexLe a b = true ∨ piLexLe b a = true := by
  induction n with
  | zero => left; rfl
  | succ m ih =>
    by_cases h1 : a 0 < b 0
    · left; unfold piLexLe; rw [ite_eq_left h1]
    · by_cases h2 : b 0 < a 0
      · right; unfold piLexLe; rw [ite_eq_left h2]
      · rcases ih (fun i => a i.succ) (fun i => b i.succ) with h | h
        · left; unfold piLexLe; rw [ite_eq_right h1, ite_eq_right h2]; exact h
        · right; unfold piLexLe; rw [ite_eq_right h2, ite_eq_right h1]; exact h

lemma piLexLe_trans [LinearOrder A] {n : ℕ} {a b c : Fin n → A}
    (hab : piLexLe a b = true) (hbc : piLexLe b c = true) :
    piLexLe a c = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold piLexLe at hab hbc ⊢
    by_cases h1 : a 0 < b 0
    · rw [ite_eq_left h1] at hab
      by_cases h2 : b 0 < c 0
      · rw [ite_eq_left (lt_trans h1 h2)]
      · by_cases h3 : c 0 < b 0
        · rw [ite_eq_right h2, ite_eq_left h3] at hbc
          exact absurd hbc (by decide)
        · rw [ite_eq_right h2, ite_eq_right h3] at hbc
          have hbc0 : b 0 = c 0 := le_antisymm (le_of_not_gt h3) (le_of_not_gt h2)
          rw [ite_eq_left (hbc0 ▸ h1)]
    · rw [ite_eq_right h1] at hab
      by_cases h2 : b 0 < a 0
      · rw [ite_eq_left h2] at hab
        exact absurd hab (by decide)
      · rw [ite_eq_right h2] at hab
        have hab0 : a 0 = b 0 := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        by_cases h3 : b 0 < c 0
        · rw [ite_eq_left h3] at hbc
          rw [ite_eq_left (hab0 ▸ h3)]
        · by_cases h4 : c 0 < b 0
          · rw [ite_eq_right h3, ite_eq_left h4] at hbc
            exact absurd hbc (by decide)
          · rw [ite_eq_right h3, ite_eq_right h4] at hbc
            have hbc0 : b 0 = c 0 := le_antisymm (le_of_not_gt h4) (le_of_not_gt h3)
            have hac : ¬ a 0 < c 0 := by rw [hab0, hbc0]; exact lt_irrefl _
            have hca : ¬ c 0 < a 0 := by rw [hab0, hbc0]; exact lt_irrefl _
            rw [ite_eq_right hac, ite_eq_right hca]
            exact ih hab hbc

/-! ### Comparación lexicográfica sobre `Chain A r k` -/

def chainLexLe [LinearOrder A] (a b : Chain A r k) : Bool :=
  chainLexLe_go k a.rows b.rows
where
  chainLexLe_go : ∀ m, (Fin m → Fin r → A) → (Fin m → Fin r → A) → Bool
    | 0, _, _ => true
    | m + 1, a, b =>
      if piLexLe (fun j => a 0 j) (fun j => b 0 j) = true then
        if piLexLe (fun j => b 0 j) (fun j => a 0 j) = true then
          chainLexLe_go m (fun (i : Fin m) => a i.succ) (fun (i : Fin m) => b i.succ)
        else true
      else false

lemma chainLexLe_refl [LinearOrder A] (a : Chain A r k) :
    chainLexLe a a = true := by
  suffices h : ∀ (m : ℕ) (b : Fin m → Fin r → A),
      chainLexLe.chainLexLe_go m b b = true from h k a.rows
  intro m
  induction m with
  | zero => intro _; rfl
  | succ n ih =>
    intro b
    unfold chainLexLe.chainLexLe_go
    rw [ite_eq_left (piLexLe_refl _), ite_eq_left (piLexLe_refl _)]
    exact ih _

end ColumnarGSets.Core
