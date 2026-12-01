module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

/-!
# Tokens: the JAM alphabet

The token alphabet of JAM (paper Definition 3.2 and `def:extended`) and the
planar/buckled distinction. These are the only definitions kept from the
original `Basic.lean`; the legacy chain type and its action were removed in
favour of `Framework/Spec.lean` (ADR-0012).

## Main definitions

- `Token Atom`: `zero` (`+0`), `pos a` (`+a`), `neg a` (`−a`), `fixed a`
  (`*a`), `pair a b` (`(+a−b)`).
- `OptionType`: `planar` vs `buckled`.
- `Token.sign`: the vertical reflection of tokens (`+ ↔ −`).

## Main results

- `Token.sign_sign`: `sign` is an involution.

## Implementation notes

The names stay in the root namespace `ColumnarGSets` (not
`ColumnarGSets.Instances.JAM`), as before the migration: `Token` is used
throughout the framework instances, and renaming it would touch every file
for no gain.

## References

- Paper §3, Definition 3.2; §6, `def:extended`.
- `Instances/JAM/Slots.lean`: the tokens are the configurations of the
  slots `{+, 0, −}` (Theorem A).
-/

@[expose] public section

namespace ColumnarGSets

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

inductive OptionType where
  | planar : OptionType
  | buckled : OptionType
  deriving DecidableEq, Repr

/-- The sign involution on tokens: swaps `pos a ↔ neg a`, fixes `zero`
and `fixed a`, and swaps the two atoms of `pair a b`
(`pair a b ↦ pair b a`). This is the "buckled" component of the `ℤ/2`
action; the "planar" component is the layer reversal. -/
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
