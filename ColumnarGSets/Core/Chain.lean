module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}

/-- Una cadena es una `k × r` matriz sobre `A`. -/
structure Chain (A : Type) (r k : ℕ) : Type where
  rows : Fin k → Fin r → A

instance [Fintype A] : Fintype (Chain A r k) :=
  Fintype.ofEquiv
    (Fin k → Fin r → A)
    { toFun := fun f => ⟨f⟩
      invFun := fun c => c.rows
      left_inv := by intro _; rfl
      right_inv := by intro c; cases c; rfl }

abbrev Row (A : Type) (r : ℕ) : Type := Fin r → A

abbrev Column (A : Type) (k : ℕ) : Type := Fin k → A

@[ext] lemma Chain.ext {c₁ c₂ : Chain A r k}
    (h : c₁.rows = c₂.rows) : c₁ = c₂ := by
  cases c₁; cases c₂; exact congrArg Chain.mk h

instance : CoeFun (Chain A r k) (fun _ => Fin k → Fin r → A) :=
  ⟨Chain.rows⟩

instance [DecidableEq A] : DecidableEq (Chain A r k) :=
  fun a b =>
    match (inferInstance : DecidableEq (Fin k → Fin r → A)) a.rows b.rows with
    | isTrue h => isTrue (Chain.ext h)
    | isFalse h => isFalse (fun hab => h (congrArg Chain.rows hab))

end ColumnarGSets.Core
