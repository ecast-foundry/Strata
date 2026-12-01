# ADR 0008: `chainToNatList` for `native_decide`

## Status
Accepted

## Context

The numerical validation of Theorem 5.7 (`numOrbitsPL n`) enumerates
`3^n` PL chains, applies `κJAM` to each, and counts the distinct results.
The implementation uses `List.dedup` on `List (Token Unit)`:

```lean
abbrev numOrbitsPL (n : ℕ) : ℕ :=
  ((allFuns n).map (fun f => chainToList n (κJAM n (plChain n f)))).dedup.length
```

where `chainToList n c : List (Token Unit)`.

**The problem**: `List.dedup` on `List (Token Unit)` requires
`DecidableEq (Token Unit)`. `Token Unit` has `deriving DecidableEq`, which
is a **derived** instance. `native_decide` cannot find native
implementation for derived instances of `DecidableEq` (it works for
`Nat.decEq`, `Bool.decEq`, etc., but not for `deriving`-generated ones).

So `native_decide` on `numOrbitsPL` fails with:

```
Could not find native implementation of external declaration
'ColumnarGSets.instDecidableEqToken.decEq._redArg'
```

**Alternatives considered**:

1. **Implement `DecidableEq (Token Unit)` manually.** Rejected: the
   manual instance would work, but it must be re-implemented for every
   atom type.
2. **Use `BEq` instead of `DecidableEq`.** Rejected: `List.dedup` is
   defined in terms of `DecidableEq` in Lean 4 core.
3. **Encode each chain as `List ℕ` and use `DecidableEq ℕ`.** Accepted.

## Decision

Define `chainToNatList` that encodes each token as its rank in `ℕ`:

```lean
abbrev chainToNatList (n : ℕ) (c : ChainJAM n) : List ℕ :=
  (List.finRange n).flatMap (fun i =>
    (List.finRange 3).map (fun j => tokenUnitRank (c.rows i j)))
```

where `tokenUnitRank : Token Unit → ℕ` is the rank function
(`zero ↦ 0`, `pos ↦ 1`, `neg ↦ 2`, `fixed ↦ 3`, `pair ↦ 4`).

And use it in `numOrbitsPL`:

```lean
abbrev numOrbitsPL (n : ℕ) : ℕ :=
  ((allFuns n).map (fun f => chainToNatList n (κJAM n (plChain n f)))).dedup.length
```

Now `dedup` operates on `List ℕ`, which uses `DecidableEq ℕ` (native in
`Init`), so `native_decide` works.

## Consequences

### Positive

- `native_decide` works for `numOrbitsPL n` for all `n = 2..8` (Theorem 5.7).
- The encoding `tokenUnitRank` is a bijection between `Token Unit` and
  `Fin 5`, so `chainToNatList` is injective on chains. This preserves the
  semantics of `dedup`.
- The same trick applies to `Token (Fin 2)` and other atom types, by
  composing with the rank of the atom.

### Negative

- The encoding is lossy in the other direction: `List ℕ` does not
  distinguish chains in general (only up to `tokenUnitRank`). For `Token Unit`,
  `tokenUnitRank` is injective, so no information is lost. For larger atom
  types, the encoding must be composed with a bijection `Atom ≃ Fin |Atom|`.
- The reader must know that `numOrbitsPL` uses `chainToNatList` (not
  `chainToList`), and that this is a workaround, not a fundamental design.

### Neutral

- The `List ℕ` encoding is also useful for debugging: it is easy to compare
  chains by their `List ℕ` representation, print them, and deduplicate them
  in Python or in the REPL.

## References

- Paper §5, Theorem 5.7.
- `ColumnarGSets/Instances/JAM/ClosedForms.lean` (implementation).
- Related: [ADR-0001](0001-use-bool-for-jamk.md),
  [ADR-0006](0006-local-abbrev-for-native-decide.md).

## Changelog

- 2026-12-01: superseded. The `native_decide` enumeration of PL orbits (`numOrbitsPL`, `chainToNatList`, `allFuns`) was removed: the number of configurations is a corollary of Theorem 5.7 for every `n` (`numOrbits_*`, `Instances/JAM/ClosedForms.lean`). `tokenUnitRank` stays: it defines the order on `Token Unit`.
