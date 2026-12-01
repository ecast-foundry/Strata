module

public import Strata.Core.Order
public import Strata.Core.Action
public import Strata.Framework.Canonical
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# Computable: a computable version of the canonical representative `κ`

This module defines `κComputable`, a **computable** version of the canonical
representative `κ`, which is the minimum of the orbit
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

- `κComputable_eq_κList`: `κComputable` is the general `κList` of
  `Framework/Canonical.lean` for the action of `P × K` on chains.
- **`κComputable_eq_κ`**: if `elems` contains every element of `P × K`,
  then `κComputable elems a = κ (P × K) a`.

## Implementation notes

The `foldr` accumulator starts at `a` (the original chain) and updates it
to `g • a` whenever `g • a` is `chainLexLe`-smaller than the current
accumulator. After processing all `g ∈ elems`, the accumulator is the
minimum of `{g • a : g ∈ elems} ∪ {a}`.

Each step `if chainLexLe (g • a) acc then g • a else acc` is
`min (g • a) acc` for the order of `Core/Order.lean`, so `κComputable` is
`κList`, whose correctness (`κList_eq_κ`) is proved once for every finite
group action. Until 2026-12-01 the numerical checks ran
`κComputable allElems` under `native_decide`; they are now corollaries of
the Closed-Form Theorem.

## References

- [ADR-0004](../../docs/adr/0004-kappa-computable.md): rationale for the
  `foldr`-based implementation and the equality with the literal `κ`.
- [ADR-0003](../../docs/adr/0003-chain-lexicographic-order.md): the order
  `chainLexLe` used in the `foldr`.
- Related: `Framework/Canonical.lean` (literal `κ`, and `κList_eq_κ`),
  `Instances/JAM/Instances.lean` (`allElems`), `Framework/Product.lean`
  (structural decomposition of `κ`).
-/

@[expose] public section

namespace Strata.Core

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
action is computable (ADR-0001), so it can be evaluated (`#eval`,
`decide`).

Correctness: `κComputable_eq_κ`. -/
def κComputable (elems : List (P × K)) (a : Chain A r k) : Chain A r k :=
  elems.foldr (fun g acc => if chainLexLe (g • a) acc then (g • a) else acc) a

/-- `κComputable` is the general `κList` for the action of `P × K` on
chains: each `if` step is `min` for the order `chainLexLe`, by definition
(`min` unfolds to the same `if`, with the same decidability instance). -/
theorem κComputable_eq_κList (elems : List (P × K)) (a : Chain A r k) :
    κComputable elems a = Strata.Framework.κList elems a :=
  rfl

/-- **Correctness of `κComputable`**: when `elems` lists every element of
`P × K`, it computes the canonical representative `κ`, the minimum of the
orbit. -/
theorem κComputable_eq_κ [Fintype P] [Fintype K] (elems : List (P × K))
    (helems : ∀ g : P × K, g ∈ elems) (a : Chain A r k) :
    κComputable elems a = Strata.Framework.κ (P × K) a := by
  rw [κComputable_eq_κList, Strata.Framework.κList_eq_κ elems helems]

end Strata.Core
