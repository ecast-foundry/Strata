module

public import ColumnarGSets.Core.Chain
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Basic

/-!
# Order: computable lexicographic order on chains

This module defines a **computable** total order `≤` on `Chain A r k`,
used to define the canonical representative `κ` (paper §4, Def. 4.7).

The order is lexicographic: chains are compared row by row, and rows are
compared component-wise. The key point is that the order is defined by
recursion (not by `LinearOrder.lift'` or `Pi.instLinearOrder`, which are
`noncomputable` in Mathlib4), so that `native_decide` works on `κ` and
downstream computations.

## Main definitions

- `piLexLe A n`: computable lexicographic comparison on `Fin n → A`.
- `chainLexLe A r k`: computable lexicographic comparison on
  `Chain A r k`, defined by recursion on `k` with `piLexLe` in each step.
- `instLinearOrderChain`: the `LinearOrder (Chain A r k)` instance.

## Main results

- `piLexLe_refl`, `piLexLe_antisymm`, `piLexLe_total`, `piLexLe_trans`:
  the `piLexLe` order is a linear order.
- `chainLexLe_antisymm`, `chainLexLe_total`, `chainLexLe_trans`: the
  `chainLexLe` order is a linear order.
- `chainLexLe_refl`: reflexivity.

## Implementation notes

The order is defined in two layers:

1. `piLexLe`: lexicographic on `Fin n → A`, by recursion on `n`.
2. `chainLexLe`: lexicographic on `Fin k → Fin r → A`, by recursion on
   `k`, comparing rows with `piLexLe`.

This two-layer structure allows reusing the `piLexLe_*` lemmas: only the
`chainLexLe_go_*` lemmas need fresh proofs.

The `LinearOrder` instance is constructed explicitly (not via
`LinearOrder.lift'`), because `LinearOrder.lift'` requires a bijection
with `Fin (card α)`, which is `noncomputable` (it uses `Fintype.equivFin`,
which itself depends on `Classical.choice` in some configurations). By
constructing the `LinearOrder` manually, we keep it computable.

## References

- Paper §4, Def. 4.7 (the order `s`).
- [ADR-0003](../../docs/adr/0003-chain-lexicographic-order.md): rationale
  for the two-layer definition and the `LinearOrder` construction.
- [ADR-0004](../../docs/adr/0004-kappa-computable.md): why the order must
  be computable (to support `κComputable` and `native_decide`).
- Related: `Canonical/Computable.lean`, `Framework/Canonical.lean`.
-/

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}

/-- Computable lexicographic comparison on `Fin n → A`.

  `piLexLe a b = true` if and only if `a ≤ b` in the lexicographic
  order induced by the `LinearOrder A`. For `n = 0`, the unique
  function is the minimum, so the result is `true`. For `n > 0`, the
  comparison of `a` and `b` is decided by the first coordinate where
  they differ; if `a 0 = b 0`, the comparison recurses on the tail. -/
def piLexLe [LinearOrder A] : ∀ {n : ℕ}, (Fin n → A) → (Fin n → A) → Bool
  | 0, _, _ => true
  | m + 1, a, b =>
    if a 0 < b 0 then true
    else if b 0 < a 0 then false
    else piLexLe (fun (i : Fin m) => a i.succ) (fun (i : Fin m) => b i.succ)

/-- `piLexLe` is reflexive. -/
lemma piLexLe_refl [LinearOrder A] {n : ℕ} (a : Fin n → A) :
    piLexLe a a = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold piLexLe
    have h1 : ¬ a 0 < a 0 := lt_irrefl _
    rw [ite_eq_right h1, ite_eq_right h1]
    exact ih (fun i => a i.succ)

/-- `piLexLe` is antisymmetric: if `a ≤ b` and `b ≤ a`, then `a = b`. -/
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

/-- `piLexLe` is total: for every `a, b`, either `a ≤ b` or `b ≤ a`. -/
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

/-- `piLexLe` is transitive: if `a ≤ b` and `b ≤ c`, then `a ≤ c`. -/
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

/-- Computable lexicographic comparison on `Chain A r k`, by recursion
  on `k`. At each step, the first rows of `a` and `b` are compared with
  `piLexLe`; if they are `piLexLe`-equal, the comparison recurses on the
  tails.

  This is the implementation underlying `chainLexLe`, kept as a
  separate definition so that its recursion on `k` is explicit and can
  be unfolded with `chainLexLe_go_succ`. -/
def chainLexLe_go [LinearOrder A] :
    ∀ m, (Fin m → Fin r → A) → (Fin m → Fin r → A) → Bool
  | 0, _, _ => true
  | m + 1, a, b =>
    if piLexLe (fun j => a 0 j) (fun j => b 0 j) = true then
      if piLexLe (fun j => b 0 j) (fun j => a 0 j) = true then
        chainLexLe_go m (fun (i : Fin m) => a i.succ) (fun (i : Fin m) => b i.succ)
      else true
    else false

/-- Unfolding lemma for `chainLexLe_go` at `m + 1`.

  This is a `rfl`-lemma: the right-hand side is definitionally equal to
  the left-hand side. It is registered separately so that `rw` can
  rewrite `chainLexLe_go (m+1) a b` into the nested `if` expression. -/
lemma chainLexLe_go_succ [LinearOrder A] {m : ℕ}
    (a b : Fin (m+1) → Fin r → A) :
    chainLexLe_go (m+1) a b =
      (if piLexLe (fun j => a 0 j) (fun j => b 0 j) = true then
        (if piLexLe (fun j => b 0 j) (fun j => a 0 j) = true then
          chainLexLe_go m (fun (i : Fin m) => a i.succ) (fun (i : Fin m) => b i.succ)
        else true)
      else false) := rfl

/-- Computable lexicographic comparison on `Chain A r k`.

  `chainLexLe a b = true` if and only if `a ≤ b` in the lexicographic
  order on chains, induced by `piLexLe` on rows. This is the order `s`
  of paper §4, Def. 4.7. -/
def chainLexLe [LinearOrder A] (a b : Chain A r k) : Bool :=
  chainLexLe_go k a.rows b.rows

/-- `chainLexLe` is reflexive. -/
lemma chainLexLe_refl [LinearOrder A] (a : Chain A r k) :
    chainLexLe a a = true := by
  suffices h : ∀ (m : ℕ) (b : Fin m → Fin r → A),
      chainLexLe_go m b b = true from h k a.rows
  intro m
  induction m with
  | zero => intro _; rfl
  | succ n ih =>
    intro b
    rw [chainLexLe_go_succ, ite_eq_left (piLexLe_refl _), ite_eq_left (piLexLe_refl _)]
    exact ih _

/-- `chainLexLe_go` is antisymmetric. -/
lemma chainLexLe_go_antisymm [LinearOrder A] :
    ∀ (m : ℕ) {a b : Fin m → Fin r → A},
      chainLexLe_go m a b = true → chainLexLe_go m b a = true → a = b
  | 0, _, _, _, _ => by funext i; exact Fin.elim0 i
  | m + 1, a, b, hab, hba => by
    rw [chainLexLe_go_succ] at hab hba
    by_cases h1 : piLexLe (fun j => a 0 j) (fun j => b 0 j) = true
    · rw [ite_eq_left h1] at hab
      by_cases h2 : piLexLe (fun j => b 0 j) (fun j => a 0 j) = true
      · rw [ite_eq_left h2] at hab
        rw [ite_eq_left h2, ite_eq_left h1] at hba
        have hrow : (fun j => a 0 j) = (fun j => b 0 j) := piLexLe_antisymm h1 h2
        have htail : (fun i : Fin m => a i.succ) = (fun i : Fin m => b i.succ) :=
          chainLexLe_go_antisymm m hab hba
        funext i j
        refine Fin.cases ?_ (fun k => ?_) i
        · exact congrFun hrow j
        · exact congrFun (congrFun htail k) j
      · rw [ite_eq_right h2] at hab
        rw [ite_eq_right h2] at hba
        exact absurd hba (by decide)
    · rw [ite_eq_right h1] at hab
      exact absurd hab (by decide)

/-- `chainLexLe_go` is total. -/
lemma chainLexLe_go_total [LinearOrder A] :
    ∀ (m : ℕ) (a b : Fin m → Fin r → A),
      chainLexLe_go m a b = true ∨ chainLexLe_go m b a = true
  | 0, _, _ => Or.inl rfl
  | m + 1, a, b => by
    by_cases h1 : piLexLe (fun j => a 0 j) (fun j => b 0 j) = true
    · by_cases h2 : piLexLe (fun j => b 0 j) (fun j => a 0 j) = true
      ·
        rw [chainLexLe_go_succ]
        rw [ite_eq_left h1, ite_eq_left h2]
        rw [chainLexLe_go_succ]
        rw [ite_eq_left h2, ite_eq_left h1]
        exact chainLexLe_go_total m _ _
      ·
        left
        rw [chainLexLe_go_succ, ite_eq_left h1, ite_eq_right h2]
    ·
      right
      have h1' : piLexLe (fun j => b 0 j) (fun j => a 0 j) = true := by
        rcases piLexLe_total (fun j => a 0 j) (fun j => b 0 j) with h | h
        · exact absurd h h1
        · exact h
      rw [chainLexLe_go_succ, ite_eq_left h1']
      by_cases h2' : piLexLe (fun j => a 0 j) (fun j => b 0 j) = true
      · exact absurd h2' h1
      · rw [ite_eq_right h2']

/-- `chainLexLe_go` is transitive. -/
lemma chainLexLe_go_trans [LinearOrder A] :
    ∀ (m : ℕ) {a b c : Fin m → Fin r → A},
      chainLexLe_go m a b = true → chainLexLe_go m b c = true →
      chainLexLe_go m a c = true
  | 0, _, _, _, _, _ => rfl
  | m + 1, a, b, c, hab, hbc => by
    rw [chainLexLe_go_succ] at hab hbc ⊢
    by_cases h1 : piLexLe (fun j => a 0 j) (fun j => b 0 j) = true
    · rw [ite_eq_left h1] at hab
      by_cases h2 : piLexLe (fun j => b 0 j) (fun j => c 0 j) = true
      · rw [ite_eq_left h2] at hbc
        rw [ite_eq_left (piLexLe_trans h1 h2)]
        by_cases h3 : piLexLe (fun j => c 0 j) (fun j => a 0 j) = true
        · rw [ite_eq_left h3]
          have hba : piLexLe (fun j => b 0 j) (fun j => a 0 j) = true :=
            piLexLe_trans h2 h3
          have hcb : piLexLe (fun j => c 0 j) (fun j => b 0 j) = true :=
            piLexLe_trans h3 h1
          rw [ite_eq_left hba] at hab
          rw [ite_eq_left hcb] at hbc
          exact chainLexLe_go_trans m hab hbc
        · rw [ite_eq_right h3]
      · rw [ite_eq_right h2] at hbc
        exact absurd hbc (by decide)
    · rw [ite_eq_right h1] at hab
      exact absurd hab (by decide)

/-- `chainLexLe` is antisymmetric. -/
lemma chainLexLe_antisymm [LinearOrder A] {a b : Chain A r k}
    (hab : chainLexLe a b = true) (hba : chainLexLe b a = true) : a = b :=
  Chain.ext (chainLexLe_go_antisymm k hab hba)

/-- `chainLexLe` is total. -/
lemma chainLexLe_total [LinearOrder A] (a b : Chain A r k) :
    chainLexLe a b = true ∨ chainLexLe b a = true :=
  chainLexLe_go_total k a.rows b.rows

/-- `chainLexLe` is transitive. -/
lemma chainLexLe_trans [LinearOrder A] {a b c : Chain A r k}
    (hab : chainLexLe a b = true) (hbc : chainLexLe b c = true) :
    chainLexLe a c = true :=
  chainLexLe_go_trans k hab hbc

/-- The `LinearOrder (Chain A r k)` instance, induced by `chainLexLe`.

  This instance is **computable** (unlike `LinearOrder.lift'` via
  `Fintype.equivFin`, which is `noncomputable`). It is what allows
  `native_decide` to be used on `κ` and on downstream computations. -/
instance [LinearOrder A] : LinearOrder (Chain A r k) where
  le a b := chainLexLe a b = true
  lt a b := chainLexLe a b = true ∧ chainLexLe b a = false
  le_refl := chainLexLe_refl
  le_trans := fun _ _ _ => chainLexLe_trans
  le_antisymm := fun _ _ => chainLexLe_antisymm
  le_total := chainLexLe_total
  toDecidableLE := fun a b => decEq (chainLexLe a b) true
  lt_iff_le_not_ge := by
    intro a b
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro h3
      rw [h3] at h2
      exact Bool.noConfusion h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h3
      have h3' : chainLexLe b a = true := by
        cases h : chainLexLe b a
        · exact absurd h h3
        · rfl
      exact h2 h3'

end ColumnarGSets.Core
