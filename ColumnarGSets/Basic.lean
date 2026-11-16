module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

/-!
# Basic: legacy types for the JAM framework

**Legacy status**: This module is the original definition of the JAM types
(`Token`, `OptionType`, `Chain`, `Row`, `Token.sign`). It is partially
superseded by `Core/Chain.lean` (the general `Chain A r k` without
`OptionType`) and `Instances/JAM/Instances.lean` (the concrete JAM token
alphabet). It is kept because the legacy files (`GroupAction.lean`,
`Equivalence.lean`, `Canonical.lean`, `ColumnMultisets.lean`,
`KappaOptimal.lean`, `Valid.lean`, `Burnside.lean`) depend on it, and
because migration is pending (see [ADR-0012](../../docs/adr/0012-legacy-migration-pending.md)).

## Main definitions

- `Token Atom`: the extended token alphabet (`zero`, `pos`, `neg`,
  `fixed`, `pair`).
- `OptionType`: `planar` vs `buckled`.
- `Row Atom := Fin 3 → Token Atom`: a single row.
- `Chain o Atom k`: a `k × 3` matrix of tokens, indexed by `OptionType`.
- `Token.sign`: the sign involution on tokens.

## Main results

- `Token.sign_sign`: `sign` is an involution.

## Implementation notes

**The `OptionType` index** on `Chain` is the legacy approach: it makes the
type carry the planar/buckled choice. The general `Core.Chain` is
`OptionType`-free, and the distinction is handled by the choice of
`MulAction` instance. See [ADR-0002](../../docs/adr/0002-planar-buckled-distinction.md)
for the rationale, and ADR-0012 for the migration plan.

**The `Token.sign` function** is defined as a `def` (not a `match` in a
`def`), which is why `native_decide` has trouble accessing it. The
buckled-action workaround (inline `match` in `signFn2`, in
`Burnside/Marks.lean`) is documented in
[ADR-0006](../../docs/adr/0006-local-abbrev-for-native-decide.md).

## References

- Paper §3, Definition 3.2 (token alphabet and `OptionType`).
- [ADR-0002](../../docs/adr/0002-planar-buckled-distinction.md): the
  planar/buckled distinction.
- [ADR-0006](../../docs/adr/0006-local-abbrev-for-native-decide.md):
  the `native_decide` workaround.
- [ADR-0012](../../docs/adr/0012-legacy-migration-pending.md): the
  migration plan.
- Related: `Core/Chain.lean` (general), `Instances/JAM/Instances.lean`
  (JAM instance).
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

abbrev Row (Atom : Type) : Type := Fin 3 → Token Atom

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


/-- The sign involution on tokens: swaps `pos a ↔ neg a`, fixes `zero`
and `fixed a`, and swaps the two atoms of `pair a b`
(`pair a b ↦ pair b a`). This is the "buckled" component of the `ℤ/2`
action; the "planar" component is the row flip `Chain.flip`. -/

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
