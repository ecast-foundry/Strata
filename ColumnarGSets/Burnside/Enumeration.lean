module

public import Mathlib.Tactic

/-!
# Enumeration: Burnside's lemma and the closed forms of Theorem 5.7

This module defines the closed forms of the paper's Theorem 5.7
(`thm:closed`) and proves, for every `n`, that they agree with the Burnside
sums grouped by conjugacy class (`burnsideSum*_eq`). The theorem itself,
on the formal model, is `card_orbits_*` in `Instances/JAM/Enumeration.lean`;
the number of configurations is `numOrbits_*` in
`Instances/JAM/ClosedForms.lean`.

## Main definitions

- `burnsideSumPL, burnsideSumBPL, burnsideSumBU, burnsideSumBBU`: the
  Burnside sums `Σ_g |Fix(g)|` for each option, grouped by conjugacy class
  (using the class sizes 1, 1, 3, 3, 2, 2 and the values of `tab:fixed`,
  `Burnside/Marks.lean`).
- `closedFormNumPL, closedFormNumBPL, closedFormNumBU, closedFormNumBBU`:
  the numerators `12 · S_n^option` of the closed forms from the paper's
  Theorem 5.7.

## Main results

- **`burnsideSumPL_eq`, …, `burnsideSumBBU_eq`**: `burnsideSum* n =
  closedFormNum* n` for every `n`, by parity (`n = 2m` or `2m + 1`) and
  `ring`. Until 2026-12-01 these were 26 `native_decide` checks for
  `n ≤ 8`.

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
- Related: `Burnside/Marks.lean`, `Burnside/ElementClasses.lean`,
  `Instances/JAM/ClosedForms.lean`.
-/

@[expose] public section

namespace ColumnarGSets.Burnside

open ColumnarGSets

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

/-! ## The closed forms, for every `n`

`n = 2m` or `n = 2m + 1`; the halvings are then explicit and both sides
are polynomials in `3^m` (resp. `6^m`, `12^m`). -/

theorem burnsideSumPL_eq (n : ℕ) : burnsideSumPL n = closedFormNumPL n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : 2 * m / 2 = m := by omega
    simp only [burnsideSumPL, closedFormNumPL, h1, h2, Nat.mul_mod_right, ite_true]
    ring
  · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    have h3 : (2 * m + 1 - 1) / 2 = m := by omega
    have h4 : (2 * m + 1) % 2 = 1 := by omega
    simp only [burnsideSumPL, closedFormNumPL, h1, h2, h3, h4, one_ne_zero, ite_false, pow_succ]
    ring

theorem burnsideSumBPL_eq (n : ℕ) : burnsideSumBPL n = closedFormNumBPL n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : 2 * m / 2 = m := by omega
    simp only [burnsideSumBPL, closedFormNumBPL, h1, h2, Nat.mul_mod_right, ite_true]
    ring
  · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h4 : (2 * m + 1) % 2 = 1 := by omega
    simp only [burnsideSumBPL, closedFormNumBPL, h1, h4, one_ne_zero, ite_false]
    ring

theorem burnsideSumBU_eq (n : ℕ) : burnsideSumBU n = closedFormNumBU n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h2 : 2 * m / 2 = m := by omega
    simp only [burnsideSumBU, closedFormNumBU, closedFormNumBPL, h2, Nat.mul_mod_right, ite_true]
    ring
  · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    have h4 : (2 * m + 1) % 2 = 1 := by omega
    simp only [burnsideSumBU, closedFormNumBU, closedFormNumBPL, h1, h2, h4, one_ne_zero, ite_false,
      pow_succ]
    ring

theorem burnsideSumBBU_eq (n : ℕ) : burnsideSumBBU n = closedFormNumBBU n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h2 : 2 * m / 2 = m := by omega
    simp only [burnsideSumBBU, closedFormNumBBU, h2, Nat.mul_mod_right, ite_true]
    ring
  · have h4 : (2 * m + 1) % 2 = 1 := by omega
    simp only [burnsideSumBBU, closedFormNumBBU, h4, one_ne_zero, ite_false]
    ring

end ColumnarGSets.Burnside
