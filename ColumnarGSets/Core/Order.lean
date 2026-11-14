module

public import ColumnarGSets.Core.Chain
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Fin
public import Mathlib.Order.Basic

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}

/-! ### Comparación lexicográfica computable sobre `Fin n → A` -/

def piLexLe [LinearOrder A] : ∀ {n : ℕ}, (Fin n → A) → (Fin n → A) → Bool
  | 0, _, _ => true
  | m + 1, a, b =>
    if a 0 < b 0 then true
    else if b 0 < a 0 then false
    else piLexLe (fun i : Fin m => a i.succ) (fun i : Fin m => b i.succ)

lemma piLexLe_refl [LinearOrder A] {n : ℕ} (a : Fin n → A) :
    piLexLe a a = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold piLexLe
    have h1 : ¬ a 0 < a 0 := lt_irrefl _
    rw [if_neg h1, if_neg h1]
    exact ih (fun i => a i.succ)

lemma piLexLe_antisymm [LinearOrder A] {n : ℕ} {a b : Fin n → A}
    (hab : piLexLe a b = true) (hba : piLexLe b a = true) : a = b := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    unfold piLexLe at hab hba
    by_cases h1 : a 0 < b 0
    · rw [if_pos h1] at hab
      rw [if_neg (lt_asymm h1), if_pos h1] at hba
      exact absurd hba (by decide)
    · by_cases h2 : b 0 < a 0
      · rw [if_neg h1, if_pos h2] at hab
        exact absurd hab (by decide)
      · rw [if_neg h1, if_neg h2] at hab hba
        have h0 : a 0 = b 0 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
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
    unfold piLexLe
    rcases lt_trichotomy (a 0) (b 0) with h | h | h
    · left; rw [if_pos h]
    · subst h
      have h1 : ¬ a 0 < a 0 := lt_irrefl _
      rw [if_neg h1, if_neg h1]
      exact ih _ _
    · right; rw [if_pos h]

lemma piLexLe_trans [LinearOrder A] {n : ℕ} {a b c : Fin n → A}
    (hab : piLexLe a b = true) (hbc : piLexLe b c = true) :
    piLexLe a c = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold piLexLe at hab hbc ⊢
    by_cases h1 : a 0 < b 0
    · rw [if_pos h1] at hab
      by_cases h2 : b 0 < c 0
      · rw [if_pos (lt_trans h1 h2)]
      · by_cases h3 : c 0 < b 0
        · rw [if_neg h2, if_pos h3] at hbc
          exact absurd hbc (by decide)
        · rw [if_neg h2, if_neg h3] at hbc
          have hbc0 : b 0 = c 0 := le_antisymm (le_of_not_gt h3) (le_of_not_gt h2)
          rw [if_pos (hbc0 ▸ h1)]
    · by_cases h2 : b 0 < a 0
      · rw [if_neg h1, if_pos h2] at hab
        exact absurd hab (by decide)
      · rw [if_neg h1, if_neg h2] at hab
        have hab0 : a 0 = b 0 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
        by_cases h3 : b 0 < c 0
        · rw [if_pos h3] at hbc
          rw [if_pos (hab0 ▸ h3)]
        · by_cases h4 : c 0 < b 0
          · rw [if_neg h3, if_pos h4] at hbc
            exact absurd hbc (by decide)
          · rw [if_neg h3, if_neg h4] at hbc
            have hbc0 : b 0 = c 0 := le_antisymm (le_of_not_gt h4) (le_of_not_gt h3)
            have hac0 : ¬ a 0 < c 0 := by rw [hab0, hbc0]; exact lt_irrefl _
            rw [if_neg hac0]
            exact ih hab hbc

/-! ### Aplanado de `Chain` y comparación lexicográfica computable -/

/-- Aplanado de `Chain A r k` a `Fin (k * r) → A`, usando la biyección
  `finProdFinEquiv : Fin k × Fin r ≃ Fin (k * r)`. -/
def chainToFlat (a : Chain A r k) : Fin (k * r) → A :=
  fun n =>
    let p := (finProdFinEquiv (m := k) (n := r)).symm n
    a.rows p.1 p.2

lemma chainToFlat_injective {a b : Chain A r k}
    (h : chainToFlat a = chainToFlat b) : a = b := by
  apply Chain.ext
  funext i j
  have key : chainToFlat a (finProdFinEquiv (m := k) (n := r) (i, j))
           = chainToFlat b (finProdFinEquiv (m := k) (n := r) (i, j)) := by
    rw [h]
  have ha : chainToFlat a (finProdFinEquiv (m := k) (n := r) (i, j)) = a.rows i j := by
    simp [chainToFlat, Equiv.symm_apply_apply]
  have hb : chainToFlat b (finProdFinEquiv (m := k) (n := r) (i, j)) = b.rows i j := by
    simp [chainToFlat, Equiv.symm_apply_apply]
  rw [ha, hb] at key
  exact key

/-- Comparación lexicográfica computable sobre `Chain A r k`. -/
def chainLexLe [LinearOrder A] (a b : Chain A r k) : Bool :=
  piLexLe (chainToFlat a) (chainToFlat b)

lemma chainLexLe_refl [LinearOrder A] (a : Chain A r k) :
    chainLexLe a a = true :=
  piLexLe_refl _

lemma chainLexLe_antisymm [LinearOrder A] {a b : Chain A r k}
    (hab : chainLexLe a b = true) (hba : chainLexLe b a = true) : a = b :=
  chainToFlat_injective (piLexLe_antisymm hab hba)

lemma chainLexLe_total [LinearOrder A] (a b : Chain A r k) :
    chainLexLe a b = true ∨ chainLexLe b a = true :=
  piLexLe_total _ _

lemma chainLexLe_trans [LinearOrder A] {a b c : Chain A r k}
    (hab : chainLexLe a b = true) (hbc : chainLexLe b c = true) :
    chainLexLe a c = true :=
  piLexLe_trans hab hbc

/-! ### Instancia `LinearOrder` computable -/

instance [LinearOrder A] : LinearOrder (Chain A r k) where
  le a b := chainLexLe a b = true
  le_refl a := chainLexLe_refl a
  le_trans _ _ _ hab hbc := chainLexLe_trans hab hbc
  le_antisymm _ _ hab hba := chainLexLe_antisymm hab hba
  le_total a b := chainLexLe_total a b
  lt a b := chainLexLe a b = true ∧ chainLexLe b a = false
  lt_iff_le_not_le a b := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro h3
      rw [h3] at h2
      exact Bool.noConfusion h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      cases h : chainLexLe b a
      · rfl
      · exact absurd h h2

end ColumnarGSets.Core
