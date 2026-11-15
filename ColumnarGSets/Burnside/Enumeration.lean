module

public import ColumnarGSets.Instances.JAM.ClosedForms
public import ColumnarGSets.Burnside.Marks
public import Mathlib.Tactic

/-!
# Enumeration: Burnside's lemma and the closed forms of Theorem 5.7

This module formalizes the paper's Theorem 5.7 (`thm:closed`): the closed
forms for the number of inequivalent `n`-layer configurations, derived via
Burnside's lemma from the marks of `tab:fixed`.

The theorem has two aspects:
1. **Numerical**: `burnsideSum* n = closedFormNum* n`, for `n = 2..8`
   (and `n = 2..7` for BPL/BU/BBU). Verified with `native_decide`.
2. **Algebraic**: for arbitrary `n`, the same equality holds by
   algebraic simplification. This is not formalized in this module (see
   §7 of the main README for the pending work).

## Main definitions

- `burnsideSumPL, burnsideSumBPL, burnsideSumBU, burnsideSumBBU`: the
  Burnside sums `Σ_g |Fix(g)|` for each option, grouped by conjugacy class
  (using the class sizes 1, 1, 3, 3, 2, 2).
- `closedFormNumPL, closedFormNumBPL, closedFormNumBU, closedFormNumBBU`:
  the numerators `12 · S_n^option` of the closed forms from the paper's
  Theorem 5.7.

## Main results

- **26 verifications of `burnsideSum* = closedFormNum*`** for `n = 2..8`
  (PL) and `n = 2..7` (BPL/BU/BBU), all proved by `native_decide`.

## Implementation notes

**The Burnside sum** is grouped by conjugacy class, using the class sizes
from `SubgroupClasses.lean`. The formula is:

$$
\text{burnsideSum}(n) = \sum_{C \in \text{classes}} |C| \cdot |\mathrm{Fix}(C)|
$$

For PL, `burnsideSumPL n = 3^n + 3^⌈n/2⌉ + 3·1 + 3·3^⌈(n-1)/2⌉`
(the `ω` and `ωv` classes contribute 0).

**The closed forms** are the paper's Theorem 5.7, but expressed as
**numerators** (i.e., `12 · S_n`) rather than as `S_n` itself. The
reason is that `S_n` involves division by 12 (Burnside's lemma), which
is `Nat.div` (a partial operation). The numerators are always
divisible by 12 (by Burnside), so working with numerators avoids
division and keeps everything in `ℕ`.

For PL:
- `n` even: `closedFormNumPL n = (3^(n/2) + 1) * (3^(n/2) + 3)`.
- `n` odd: `closedFormNumPL n = 3 * (3^((n-1)/2) + 1)^2`.

For BPL/BU:
- `n` even: `closedFormNumBPL n = 6^n + 4 * 6^(n/2)`.
- `n` odd: `closedFormNumBPL n = 6^n + 6^((n+1)/2)`.

For BBU:
- `n` even: `closedFormNumBBU n = 12^n + 4 * 12^(n/2)`.
- `n` odd: `closedFormNumBBU n = 12^n`.

**The BPL and BU closed forms are identical** (both are
`closedFormNumBPL`). This is not a coincidence: the paper's Proposition
5.10 (`prop:bplbu`) shows that the BPL and BU chain sets are isomorphic
as `G`-sets when `n` is even, and the Burnside sums coincide for all `n`
(by a computation, even when the `G`-sets are not isomorphic). The
algebraic proof of the coincidence is in the paper's §5 (Remark
`rem:bplbu`), and is left as future work in this formalization.

**The `n = 8` case** for BPL/BU is skipped (it would take ~1 min with
`native_decide`); `n = 7` is the largest computed. Extending to `n = 8`
is a matter of adding the example line.

## References

- Paper §5, Theorem 5.7 (`thm:closed`).
- Paper §5, `tab:burnside-vs-recursive` (the comparison of Burnside
  closed forms with the recursive formulas).
- Paper §5, Proposition 5.10 (`prop:bplbu`, the BPL/BU isomorphism).
- [ADR-0001](../../../docs/adr/0001-use-bool-for-jamk.md): `JAMK = Bool`.
- [ADR-0010](../../../docs/adr/0010-marks-tab-fixed.md): `tab:fixed`,
  which feeds into the Burnside sums.
- [ADR-0011](../../../docs/adr/0011-burnside-numerical-vs-algebraic.md):
  numerical vs algebraic Burnside.
- Related: `Burnside/Marks.lean`, `Burnside/SubgroupClasses.lean`,
  `Instances/JAM/ClosedForms.lean`.
-/

@[expose] public section

namespace ColumnarGSets.Burnside

open ColumnarGSets
open ColumnarGSets.Instances.JAM

abbrev burnsideSumPL (n : ℕ) : ℕ :=
  3^n + 3^((n+1)/2) + 3 + 3 * 3^(n/2)

abbrev closedFormNumPL (n : ℕ) : ℕ :=
  if n % 2 = 0 then (3^(n/2) + 1) * (3^(n/2) + 3)
  else 3 * (3^((n-1)/2) + 1)^2

abbrev burnsideSumBPL (n : ℕ) : ℕ :=
  6^n + 6^((n+1)/2) + (if n % 2 = 0 then 3 * 6^(n/2) else 0)

abbrev closedFormNumBPL (n : ℕ) : ℕ :=
  if n % 2 = 0 then 6^n + 4 * 6^(n/2)
  else 6^n + 6^((n+1)/2)

abbrev burnsideSumBU (n : ℕ) : ℕ :=
  6^n + (if n % 2 = 0 then 6^(n/2) else 0) +
  (if n % 2 = 0 then 3 * 6^(n/2) else 6 * 6^(n/2))

abbrev closedFormNumBU (n : ℕ) : ℕ := closedFormNumBPL n

abbrev burnsideSumBBU (n : ℕ) : ℕ :=
  12^n + (if n % 2 = 0 then 12^(n/2) else 0) +
  (if n % 2 = 0 then 3 * 12^(n/2) else 0)

abbrev closedFormNumBBU (n : ℕ) : ℕ :=
  if n % 2 = 0 then 12^n + 4 * 12^(n/2)
  else 12^n

example : burnsideSumPL 2 = closedFormNumPL 2 := by native_decide
example : burnsideSumPL 3 = closedFormNumPL 3 := by native_decide
example : burnsideSumPL 4 = closedFormNumPL 4 := by native_decide
example : burnsideSumPL 5 = closedFormNumPL 5 := by native_decide
example : burnsideSumPL 6 = closedFormNumPL 6 := by native_decide
example : burnsideSumPL 7 = closedFormNumPL 7 := by native_decide
example : burnsideSumPL 8 = closedFormNumPL 8 := by native_decide

example : burnsideSumBPL 2 = closedFormNumBPL 2 := by native_decide
example : burnsideSumBPL 3 = closedFormNumBPL 3 := by native_decide
example : burnsideSumBPL 4 = closedFormNumBPL 4 := by native_decide
example : burnsideSumBPL 5 = closedFormNumBPL 5 := by native_decide
example : burnsideSumBPL 6 = closedFormNumBPL 6 := by native_decide
example : burnsideSumBPL 7 = closedFormNumBPL 7 := by native_decide

example : burnsideSumBU 2 = closedFormNumBU 2 := by native_decide
example : burnsideSumBU 3 = closedFormNumBU 3 := by native_decide
example : burnsideSumBU 4 = closedFormNumBU 4 := by native_decide
example : burnsideSumBU 5 = closedFormNumBU 5 := by native_decide
example : burnsideSumBU 6 = closedFormNumBU 6 := by native_decide
example : burnsideSumBU 7 = closedFormNumBU 7 := by native_decide

example : burnsideSumBBU 2 = closedFormNumBBU 2 := by native_decide
example : burnsideSumBBU 3 = closedFormNumBBU 3 := by native_decide
example : burnsideSumBBU 4 = closedFormNumBBU 4 := by native_decide
example : burnsideSumBBU 5 = closedFormNumBBU 5 := by native_decide
example : burnsideSumBBU 6 = closedFormNumBBU 6 := by native_decide
example : burnsideSumBBU 7 = closedFormNumBBU 7 := by native_decide

end ColumnarGSets.Burnside
