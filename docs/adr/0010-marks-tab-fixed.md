# ADR 0010: Marks table verified numerically

## Status
Accepted

## Context

The Fixed-Point Table gives the fixed-point counts `|Fix(g)|` for
each conjugacy class of `G` and each of the 4 binary options (PL, BPL, BU,
BBU):

| Class | PL | BPL | BU | BBU |
|---|---|---|---|---|
| `e` | `3^n` | `6^n` | `6^n` | `12^n` |
| `v` | `3^⌈n/2⌉` | `6^⌈n/2⌉` | `6^(n/2)` / `0` | `12^(n/2)` / `0` |
| `τ` | `1` | `0` | `0` | `0` |
| `τv` | `3^⌈(n-1)/2⌉` | `6^(n/2)` / `0` | `6^(n/2)` / `2·6^((n-1)/2)` | `12^(n/2)` / `0` |
| `ω` | `0` | `0` | `0` | `0` |
| `ωv` | `0` | `0` | `0` | `0` |

**The question**: how to formalize this table.

**Alternatives considered**:

1. **Prove `|Fix(g)| = ...` for each class and each option, for arbitrary
   `n`.** This is the "algebraic" approach: requires induction on `n` and
   combinatorial reasoning (palindromes, signed palindromes, etc.). It is
   the final goal, but expensive.
2. **Verify `|Fix(g)| = ...` numerically for `n = 2, 3` (or more).**
   This is the "numerical" approach: enumerate `X_n` for small `n`, filter
   by fixed points, and use `native_decide` to check the count. It is fast,
   but only covers small `n`.
3. **A combination: numerical for small `n`, algebraic later.** Accepted.

## Decision

Implement the numerical approach for `n = 2, 3` (and extend to `n = 4` if
feasible):

1. **`fixCountPL g n`**: count the fixed points of `g` in `XPL n` using
   `allFunsPL` (enumerating `3^n` chains) and `chainEqBool1`.

2. **`fixCountBPL/BU/BBU g n`**: same, for the other 3 options, using
   `allFunsBPL/BU/BBU` and `chainEqBool2`.

3. **`native_decide` on the 48 examples** (4 options × 6 classes × 2 values
   of `n`).

The algebraic version (for arbitrary `n`) is documented as pending
(see ADR-0011).

## Consequences

### Positive

- The 48 numerical verifications pass, confirming the Fixed-Point
  Table for `n = 2, 3`.
- The implementation is reusable: extending to `n = 4` is just adding
  examples.
- The numerical approach does not require induction or combinatorial
  proofs, so it is straightforward to implement.

### Negative

- The numerical approach does not prove the formulas for arbitrary `n`.
  It only confirms them for small `n`. The algebraic version (induction
  + combinatorics) is needed for a full formalization.
- The 48 examples use `native_decide`, so they require the full build
  (`lake build Strata columnar_gsets_main`).

### Neutral

- The Fixed-Point Table is a key input for Burnside's lemma (the Closed-Form Theorem).
  The numerical verification of the table and the numerical verification
  of `burnsideSum* = closedFormNum*` together give a complete numerical
  validation of the Closed-Form Theorem.

## References

- `Strata/Burnside/Marks.lean` (implementation).
- Related: [ADR-0011](0011-burnside-numerical-vs-algebraic.md).

## Changelog

- 2026-12-01: the Fixed-Point Table is now proved for every `n` on the formal model (`card_fixed_*`, `Burnside/Marks.lean`, from `card_fixed_jam` and the fixed-row profiles of the six classes, checked by the kernel). The separate enumeration (`applyG'`, `GBool`, `fixCount*`) and its 48 `native_decide` checks were removed.
- 2026-12-16: `Burnside/Marks.lean` is now `Instances/JAM/Marks.lean` (ADR-0021).
- 2026-12-16: `tabFixed` is now `ColumnarSpec.fixOfProfile` (ADR-0022).
