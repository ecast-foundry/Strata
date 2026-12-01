# ADR 0011: Burnside numerical vs algebraic

## Status
Accepted

## Context

The Closed-Form Theorem (closed forms for the number of orbits) follows
from Burnside's lemma:

$$
S_n = \frac{1}{|G|} \sum_{g \in G} |\mathrm{Fix}(g)|
    = \frac{1}{12} \left( q^n + |\mathrm{Fix}(v)| + 3|\mathrm{Fix}(\tau)|
      + 3|\mathrm{Fix}(\tau v)| \right).
$$

Substituting the marks from the Fixed-Point Table (ADR-0010) and simplifying
algebraically yields closed forms:
- PL: `(3^{n/2}+1)(3^{n/2}+3)/12` (n even), `(3^{(n-1)/2}+1)^2/4` (n odd).
- BPL/BU: `(6^n + 4·6^{n/2})/12` (n even), `(6^n + 6^{(n+1)/2})/12` (n odd).
- BBU: `(12^n + 4·12^{n/2})/12` (n even), `12^{n-1}` (n odd).

**The question**: how to formalize this.

**Alternatives considered**:

1. **Algebraic**: prove `Burnside sum = closedForm` for arbitrary `n` by
   induction. This is the "real" proof, but requires:
   - Proving `|Fix(g)| = ...` for arbitrary `n` (the algebraic version of
     the Fixed-Point Table, ADR-0010).
   - Algebraic simplification of the Burnside sum.
   - Case analysis on parity of `n`.
   It is ~3-4 hours of work.

2. **Numerical**: verify `burnsideSum = closedFormNum` for `n = 2..8`
   with `native_decide`. This is fast (26 verifications), but only covers
   small `n`.

3. **Combination: numerical first, algebraic later.** Accepted.

## Decision

Implement the numerical approach for `n = 2..8`:

```lean
abbrev burnsideSumPL (n : ℕ) : ℕ :=
  3^n + 3^((n+1)/2) + 3 + 3 * 3^(n/2)

abbrev closedFormNumPL (n : ℕ) : ℕ :=
  if n % 2 = 0 then (3^(n/2) + 1) * (3^(n/2) + 3)
  else 3 * (3^((n-1)/2) + 1)^2

example : burnsideSumPL 2 = closedFormNumPL 2 := by native_decide
-- ... for n = 2..8
```

The 4 options (PL, BPL, BU, BBU) are covered, with 26 verifications total.

The algebraic version is documented as pending (see the README).

## Consequences

### Positive

- The numerical validation of the Closed-Form Theorem is complete for `n = 2..8`.
- The `closedFormNum*` functions are the "numerators" of `12 · S_n`, so
  `S_n = closedFormNum n / 12` when `closedFormNum n` is divisible by 12
  (which is the case by Burnside).
- The implementation is reusable: extending to `n = 9, 10, ...` is just
  adding examples.

### Negative

- The algebraic version (for arbitrary `n`) is not formalized. This is a
  significant gap for a "complete" formalization: a referee might ask
  "does the formula hold for `n = 100`?" The numerical version only
  confirms it for `n ≤ 8`.
- The algebraic version is planned, but it depends on the algebraic
  version of the Fixed-Point Table (ADR-0010), which is also pending.

### Neutral

- The `burnsideSum*` functions encode the Burnside formula literally
  (as a sum of class contributions). The `closedFormNum*` functions encode
  the closed forms. The equivalence is what the Closed-Form Theorem asserts,
  and the numerical verification confirms it for small `n`.

## References

- `Strata/Burnside/Enumeration.lean` (implementation).
- Related: [ADR-0010](0010-marks-tab-fixed.md).

## Changelog

- 2026-11-30: the algebraic side is done for the four binary options:
  `Instances/JAM/Enumeration.lean` proves the Closed-Form Theorem for all `n ≥ 2` from
  `Framework/FixedPoints.lean` (Burnside + fixed points by cycles).
  `native_decide` remains only for the finite profile of each option; the
  numerical checks of `Burnside/Enumeration.lean` are kept as a cross-check.
- 2026-12-01: the numerical side is gone. `burnsideSum*_eq` proves the Burnside sums equal the closed forms for every `n` (by parity and `ring`), and the values for `n ≤ 8` are corollaries (`numOrbits_values`). No `native_decide` remains in the library.
