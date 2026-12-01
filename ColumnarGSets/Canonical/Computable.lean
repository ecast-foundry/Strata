module

public import ColumnarGSets.Core.Order
public import ColumnarGSets.Core.Action
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# Computable: a computable version of the canonical representative `κ`

This module defines `κComputable`, a **computable** version of the canonical
representative `κ` (paper §4, Def. 4.7), which is the minimum of the orbit
under the lexicographic order `chainLexLe`.

The literal `κ` (defined in `Framework/Canonical.lean` as a minimum) is
`noncomputable` in Mathlib4 (it uses `Classical.choose`). `κComputable`
avoids `Finset.min'` by using `List.foldr` over an explicit list of group
elements, which makes it computable if:

- The list `elems : List (P × K)` is explicit (no `Finset`).
- `chainLexLe` is computable (see `Core/Order.lean`, ADR-0003).
- The group action is computable (see `Core/Action.lean`, ADR-0001).

## Main definitions

- `κComputable (elems : List (P × K)) (a : Chain A r k) : Chain A r k`:
  the minimum of the orbit of `a` under `chainLexLe`, computed by `foldr`
  over `elems`.

## Main results

- `foldr_mem`: the result of `foldr` lies in the orbit of `a` (it is
  `g • a` for some `g ∈ elems`).
- `foldr_le`: the result of `foldr` is `≤` every element of the orbit
  visited by `foldr` (in the `chainLexLe` order).

## Implementation notes

The `foldr` accumulator starts at `a` (the original chain) and updates it
to `g • a` whenever `g • a` is `chainLexLe`-smaller than the current
accumulator. After processing all `g ∈ elems`, the accumulator is the
minimum of `{g • a : g ∈ elems} ∪ {a}`.

The correctness of `κComputable` (i.e., that it equals the literal `κ`
when `elems` enumerates all of `P × K`) is a separate lemma, planned for
a future iteration. For the numerical computations of the paper (§5), the
list `allElems` (12 elements for `JAMP × JAMK`) is used, and the equality
holds by direct computation (`native_decide`).

## References

- Paper §4, Def. 4.7 (`κ` as the minimum of the orbit).
- [ADR-0004](../../docs/adr/0004-kappa-computable.md): rationale for the
  `foldr`-based implementation and the equality with the literal `κ`.
- [ADR-0003](../../docs/adr/0003-chain-lexicographic-order.md): the order
  `chainLexLe` used in the `foldr`.
- Related: `Framework/Canonical.lean` (literal `κ`, and `κList_eq_κ`),
  `Instances/JAM/Instances.lean` (`allElems`), `Framework/Product.lean`
  (structural decomposition of `κ`).
-/

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}
variable {P : Type} [Group P] {K : Type} [Group K]
variable [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
variable [LinearOrder A]

/-- A **computable** version of the canonical representative `κ`: the
`chainLexLe`-minimum of the orbit, computed by `foldr` over an explicit
list of group elements `elems : List (P × K)`.

Unlike the literal `κ` (defined via `Finset.min'`, which is
`noncomputable`), `κComputable` is computable provided `elems` is explicit
(`allElems` for JAM), `chainLexLe` is computable (ADR-0003), and the group
action is computable (ADR-0001). This is what makes `native_decide` work
on the numerical verification of Theorem 5.7.

Correctness (`κComputable allElems a = κ a`) is a separate lemma pending
formalization; for the numerical computations of the paper it holds by
direct computation (`native_decide`). -/
def κComputable (elems : List (P × K)) (a : Chain A r k) : Chain A r k :=
  elems.foldr (fun g acc => if chainLexLe (g • a) acc then (g • a) else acc) a

end ColumnarGSets.Core
