module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace ColumnarGSets

/-- El alfabeto extendido de tokens. -/
inductive Token (Atom : Type) : Type where
  | zero  : Token Atom
  | pos   : Atom → Token Atom
  | neg   : Atom → Token Atom
  | fixed : Atom → Token Atom
  | pair  : Atom → Atom → Token Atom
  deriving DecidableEq, Repr

instance [Fintype Atom] : Fintype (Token Atom) :=
  Fintype.ofEquiv
    (Unit ⊕ Atom ⊕ Atom ⊕ Atom ⊕ (Atom × Atom))
    { toFun := fun x => match x with
        | .inl () => .zero
        | .inr (.inl a) => .pos a
        | .inr (.inr (.inl a)) => .neg a
        | .inr (.inr (.inr (.inl a))) => .fixed a
        | .inr (.inr (.inr (.inr (a, b)))) => .pair a b
      invFun := fun t => match t with
        | .zero => .inl ()
        | .pos a => .inr (.inl a)
        | .neg a => .inr (.inr (.inl a))
        | .fixed a => .inr (.inr (.inr (.inl a)))
        | .pair a b => .inr (.inr (.inr (.inr (a, b))))
      left_inv := by intro x; rcases x with _ | _ | _ | _ | _ <;> rfl
      right_inv := by intro t; cases t <;> rfl }

/-- Planar vs buckled (Definición 3.2 del artículo). -/
inductive OptionType where
  | planar : OptionType
  | buckled : OptionType
  deriving DecidableEq, Repr

/-- Una fila (capa) es un mapa `Fin 3 → Token Atom`. -/
abbrev Row (Atom : Type) : Type := Fin 3 → Token Atom

/-- Una cadena JAM de longitud `k` para una opción dada. -/
structure Chain (o : OptionType) (Atom : Type) (k : ℕ) : Type where
  rows : Fin k → Row Atom

instance [Fintype Atom] (o : OptionType) (k : ℕ) : Fintype (Chain o Atom k) :=
  Fintype.ofEquiv
    (Fin k → Row Atom)
    { toFun := fun f => ⟨f⟩
      invFun := fun c => c.rows
      left_inv := by intro _; rfl
      right_inv := by intro c; cases c; rfl }

instance [DecidableEq (Row Atom)] (o : OptionType) (k : ℕ) :
    DecidableEq (Chain o Atom k) :=
  fun a b => decidable_of_iff (a.rows = b.rows) ⟨
    fun h => by cases a; cases b; simp_all,
    fun h => by subst h; rfl⟩

instance (o : OptionType) (Atom : Type) (k : ℕ) :
    CoeFun (Chain o Atom k) (fun _ => Fin k → Row Atom) :=
  ⟨Chain.rows⟩

/-- Involución de signo sobre tokens. -/
def Token.sign : Token Atom → Token Atom
  | .zero     => .zero
  | .pos a    => .neg a
  | .neg a    => .pos a
  | .fixed a  => .fixed a
  | .pair a b => .pair b a

@[simp] theorem Token.sign_sign (t : Token Atom) :
    t.sign.sign = t := by
  cases t <;> rfl

end ColumnarGSets
