# ADR 0001: Use `Bool` instead of `Multiplicative (ZMod 2)` for JAMK

## Status
Accepted

## Context

The JAM framework has a symmetry group `G = S₃ × ℤ/2`. In the abstract
formalization (`Core/`), the group is parametric in `K`, so any group
`K` works. However, for the concrete JAM instance (`Instances/JAM/`), we
must choose a specific type for the `ℤ/2` factor.

The paper uses `ℤ/2` abstractly. The natural encoding in Mathlib4 is
`Multiplicative (ZMod 2)`, which is what we initially used in
`Instances/JAM/Instances.lean`.

**The problem**: `ZMod 2` in Mathlib4 carries a `Field` instance that is
`noncomputable` (it uses `Classical.choice` internally). This propagates:
any `MulAction (Multiplicative (ZMod 2)) X` inherits the `noncomputable`
attribute on the operation, which **blocks `native_decide`** on all
downstream computations:

- `numOrbitsPL n` (numerical validation of Theorem 5.7).
- `fixCountPL g n`, `fixCountBPL g n`, etc. (marks table).
- `burnsideSumPL n`, `burnsideSumBBU n` (Burnside enumeration).

Without a computable `K`, the entire numerical validation chapter of the
paper cannot be formalized in Lean.

**Alternatives considered**:

1. **Keep `Multiplicative (ZMod 2)` and mark all downstream
   `noncomputable`.** Rejected: it makes the numerical validation
   impossible, which is a core contribution of the paper (§5).
2. **Use `Fin 2` with `+ mod 2`.** Rejected: `Fin 2` also has a
   `Field`-like instance in some Mathlib4 versions, and the group laws
   are more verbose than `Bool`.
3. **Use `Bool` with `Bool.xor`.** Accepted.

## Decision

Use `Bool` with `Bool.xor` as the group operation:

```lean
abbrev JAMK := Bool

instance : Group Bool where
  mul := Bool.xor
  one := false
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul_cancel := fun a => by cases a <;> rfl
