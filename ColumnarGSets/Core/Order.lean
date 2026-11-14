module

public import ColumnarGSets.Core.Chain
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Basic

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}

/-! ### Comparación lexicográfica computable

Definimos `chainLexLe : Chain A r k → Chain A r k → Bool` por recursión
estructural, sin usar `LinearOrder.lift' Fintype.equivFin` (que es
`noncomputable`). Esto permite `native_decide` sobre expresiones que
involucren el orden.
-/

/-- Comparación lexicográfica sobre `Fin n → A`, computable. -/
def piLexLe [LinearOrder A] : ∀ {n : ℕ}, (Fin n → A) → (Fin n → A) → Bool
  | 0, _, _ => true
  | m + 1, a, b =>
    if a 0 < b 0 then true
    else if b 0 < a 0 then false
    else piLexLe (fun i : Fin m => a i.succ) (fun i : Fin m => b i.succ)

/-- Comparación lexicográfica sobre `Chain A r k`, computable. -/
def chainLexLeAux [LinearOrder A] :
    ∀ m, (Fin m → Fin r → A) → (Fin m → Fin r → A) → Bool
  | 0, _, _ => true
  | m + 1, a, b =>
    if piLexLe (fun j => a 0 j) (fun j => b 0 j) then
      if piLexLe (fun j => b 0 j) (fun j => a 0 j) then
        chainLexLeAux m (fun i => a i.succ) (fun i => b i.succ)
      else true
    else false

/-- Comparación lexicográfica sobre `Chain A r k`. -/
def chainLexLe [LinearOrder A] (a b : Chain A r k) : Bool :=
  chainLexLeAux k a.rows b.rows

/-! ### Propiedades elementales -/

lemma piLexLe_refl [LinearOrder A] {n : ℕ} (a : Fin n → A) :
    piLexLe a a = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold piLexLe
    simp only
    have h1 : ¬ a 0 < a 0 := lt_irrefl _
    rw [if_neg h1, if_neg h1]
    exact ih (fun i => a i.succ)

lemma chainLexLeAux_refl [LinearOrder A] :
    ∀ (m : ℕ) (a : Fin m → Fin r → A), chainLexLeAux m a a = true
  | 0, _ => rfl
  | m + 1, a => by
    unfold chainLexLeAux
    rw [piLexLe_refl, if_pos rfl, piLexLe_refl, if_pos rfl]
    exact chainLexLeAux_refl m (fun i => a i.succ)

lemma chainLexLe_refl [LinearOrder A] (a : Chain A r k) :
    chainLexLe a a = true :=
  chainLexLeAux_refl k a.rows

/-! ### Propiedades de orden

Los tres lemas siguientes son la parte técnica. Se dejan como `sorry` para
una iteración dedicada; `chainLexLe` ya es computable y utilizable en
`native_decide`, y los `sorry` son solo para construir la instancia
`LinearOrder` (que no es necesaria para la validación numérica). -/

lemma piLexLe_antisymm [LinearOrder A] {n : ℕ} {a b : Fin n → A}
    (hab : piLexLe a b = true) (hba : piLexLe b a = true) : a = b := by
  sorry

lemma piLexLe_total [LinearOrder A] {n : ℕ} (a b : Fin n → A) :
    piLexLe a b = true ∨ piLexLe b a = true := by
  sorry

lemma piLexLe_trans [LinearOrder A] {n : ℕ} {a b c : Fin n → A}
    (hab : piLexLe a b = true) (hbc : piLexLe b c = true) :
    piLexLe a c = true := by
  sorry

lemma chainLexLeAux_antisymm [LinearOrder A] :
    ∀ (m : ℕ) {a b : Fin m → Fin r → A}
    (_ : chainLexLeAux m a b = true) (_ : chainLexLeAux m b a = true), a = b
  | 0, _, _, _, _ => by funext i; exact Fin.elim0 i
  | m + 1, a, b, hab, hba => by
    sorry

lemma chainLexLe_antisymm [LinearOrder A] {a b : Chain A r k}
    (hab : chainLexLe a b = true) (hba : chainLexLe b a = true) : a = b := by
  apply Chain.ext
  exact chainLexLeAux_antisymm k hab hba

lemma chainLexLe_total [LinearOrder A] (a b : Chain A r k) :
    chainLexLe a b = true ∨ chainLexLe b a = true := by
  sorry

lemma chainLexLe_trans [LinearOrder A] {a b c : Chain A r k}
    (hab : chainLexLe a b = true) (hbc : chainLexLe b c = true) :
    chainLexLe a c = true := by
  sorry

/-! ### Instancia `LinearOrder` computable (pendiente de cerrar los `sorry`)

Una vez cerrados los `sorry` de arriba, esta instancia es `computable` y
reemplaza a la de `Canonical.lean`. -/

-- instance [LinearOrder A] : LinearOrder (Chain A r k) where
--   le a b := chainLexLe a b = true
--   ...

end ColumnarGSets.Core
