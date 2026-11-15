# ADR 0002: Planar/Buckled distinction via `OptionType`

## Status
Accepted

## Context

The paper (§3, Def. 3.2) distinguishes two classes of JAM options:

- **Planar-type** (options 1, 2, 5): the `ℤ/2` factor of `G` acts only on the
  layer order (row flip). Tokens are unchanged.
- **Buckled-type** (options 3, 4, 6, 7, 8): the `ℤ/2` factor acts on both the
  layer order and the token sign (or exchanges the two atoms of a buckled pair).

The same abstract group `G = S₃ × ℤ/2` acts in both cases, but the realization
of the `ℤ/2` factor on tokens differs. This must be reflected in the type
system so that `Chain` is not polymorphic in a way that loses the distinction.

**Alternatives considered**:

1. **A single `Chain` type with a runtime `OptionType` field.** Rejected:
   the distinction is structural (it affects the `MulAction` instance), not
   a runtime parameter.
2. **Two separate `Chain` types (`PlanarChain`, `BuckledChain`).** Rejected:
   duplicates all the generic lemmas (`Chain.ext`, `Fintype`, `CoeFun`, etc.).
3. **`Chain` indexed by `OptionType`.** Accepted: one structure, two indices.

## Decision

Define `Chain` indexed by `OptionType`:

```lean
inductive OptionType where
  | planar  : OptionType
  | buckled : OptionType

structure Chain (o : OptionType) (Atom : Type) (k : ℕ) : Type where
  rows : Fin k → Row Atom
```

The `MulAction G (Chain o Atom k)` instance dispatches on `o`:

```lean
def Chain.rowSignInvolution (o : OptionType) (c : Chain o Atom k) : Chain o Atom k :=
  match o with
  | .planar  => c.flip
  | .buckled => (c.flip).sign
```

For the new general formalization (`Core/Chain.lean`), `Chain` is **not**
indexed by `OptionType`: it is `Chain A r k` with `A`, `r`, `k` free. The
`OptionType` distinction is a JAM-specific concern, handled in
`Instances/JAM/` by choosing the appropriate `MulAction` instance
(trivial sign for planar, sign flip for buckled).

## Consequences

### Positive

- One `Chain` structure, two `OptionType` indices. No duplication of generic
  lemmas (`ext`, `Fintype`, `CoeFun`).
- The `MulAction` instance knows, at the type level, which action to apply.
- In the general formalization, `Chain A r k` is `OptionType`-free, which
  keeps `Core/` JAM-agnostic.

### Negative

- `Chain o Atom k` carries `o` in the type, which means that two chains of
  different `OptionType` are **not** the same type. They cannot be compared
  or mixed without explicit coercions. This is intentional, but it requires
  some care when generalizing.

### Neutral

- The legacy files in the root use `Chain o Atom k`. The new general files
  use `Chain A r k`. Both coexist; migration is pending (see ADR-0012).

## References

- Paper §3, Definition 3.2.
- `ColumnarGSets/Basic.lean` (legacy `Chain`).
- `ColumnarGSets/Core/Chain.lean` (general `Chain`).
- Related: [ADR-0012](0012-legacy-migration-pending.md).
