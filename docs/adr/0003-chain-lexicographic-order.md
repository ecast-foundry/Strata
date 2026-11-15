# ADR 0003: Chain lexicographic order via `piLexLe` composition

## Status
Accepted

## Context

The canonical representative `κ` (paper §4, Def. 4.7) requires a **total
order** `s` on `Chain A r k`. The canonical form is defined as the
minimum of the orbit under this order:

$$
\kappa(a) = \arg\min_{x \in \mathrm{Orb}(a)} s(x).
$$

For `κ` to be well-defined, we need:
- **Totality**: for all `a, b`, `s(a) ≤ s(b) ∨ s(b) ≤ s(a)`.
- **Antisymmetry**: `s(a) ≤ s(b) ∧ s(b) ≤ s(a) → a = b`.
- **Transitivity**: `s(a) ≤ s(b) ∧ s(b) ≤ s(c) → s(a) ≤ s(c)`.
- **Computability**: to use `κ` inside `native_decide` (e.g., in
  `numOrbitsPL`), the order must be natively computable.

The paper (§4, Def. 4.7) defines `s` as the lexicographic order on the
serialized string of the chain. In Lean, we need a constructive
definition.

**Alternatives considered**:

1. **`LinearOrder.lift' (Fintype.equivFin _)`.** Gives a total order
   automatically, but it is `noncomputable` (uses `Classical.choice`
   internally). This was our initial implementation; it blocked
   `native_decide` on `κ`-dependent computations.
2. **`Pi.instLinearOrder`** (component-wise on `Fin k → Fin r → A`).
   Also `noncomputable` in Mathlib4, for the same reason.
3. **Manual lexicographic order via `piLexLe`**. Computable, but
   requires proving antisymmetry, totality, transitivity by induction.
   Accepted.

## Decision

Define the order in layers:

**Layer 1: `piLexLe` on `Fin n → A`.**

```lean
def piLexLe [LinearOrder A] : ∀ {n : ℕ}, (Fin n → A) → (Fin n → A) → Bool
  | 0, _, _ => true
  | m + 1, a, b =>
    if a 0 < b 0 then true
    else if b 0 < a 0 then false
    else piLexLe (fun (i : Fin m) => a i.succ) (fun (i : Fin m) => b i.succ)
```

This is the standard lexicographic order on tuples, computable if `A` has
a decidable `LinearOrder`.

**Layer 2: `chainLexLe` on `Chain A r k`.**

```lean
def chainLexLe_go [LinearOrder A] :
    ∀ m, (Fin m → Fin r → A) → (Fin m → Fin r → A) → Bool
  | 0, _, _ => true
  | m + 1, a, b =>
    if piLexLe (fun j => a 0 j) (fun j => b 0 j) = true then
      if piLexLe (fun j => b 0 j) (fun j => a 0 j) = true then
        chainLexLe_go m (fun (i : Fin m) => a i.succ) (fun (i : Fin m) => b i.succ)
      else true
    else false

def chainLexLe [LinearOrder A] (a b : Chain A r k) : Bool :=
  chainLexLe_go k a.rows b.rows
```

This composes `piLexLe` (for rows) with `chainLexLe_go` (for chains).

**Layer 3: structural lemmas.**

Prove by induction on `k` (using `piLexLe_*` in each step):
- `chainLexLe_go_antisymm`
- `chainLexLe_go_total`
- `chainLexLe_go_trans`

Then lift to `Chain A r k`:
- `chainLexLe_antisymm`
- `chainLexLe_total`
- `chainLexLe_trans`

**Layer 4: `LinearOrder (Chain A r k)`.**

```lean
instance [LinearOrder A] : LinearOrder (Chain A r k) where
  le a b := chainLexLe a b = true
  lt a b := chainLexLe a b = true ∧ chainLexLe b a = false
  le_refl := chainLexLe_refl
  le_trans := fun _ _ _ => chainLexLe_trans
  le_antisymm := fun _ _ => chainLexLe_antisymm
  le_total := chainLexLe_total
  toDecidableLE := fun a b => decEq (chainLexLe a b) true
  lt_iff_le_not_ge := by ...
```

## Consequences

### Positive

- Fully computable: `native_decide` works on `chainLexLe`, and therefore
  on `κ`, `numOrbitsPL`, and all downstream computations.
- Reuses the 4 `piLexLe_*` lemmas for the row level: only the 3
  `chainLexLe_go_*` lemmas need fresh proofs.
- The order is defined for `Chain A r k` for any `A` with `LinearOrder A`,
  so it is general (not JAM-specific). The same order is used in `Core/`
  and in `Instances/JAM/`.

### Negative

- Significant proof effort: ~400 lines of case analysis for the
  `chainLexLe_go_*` lemmas. Each case involves nested `if` statements
  that must be carefully destructed with `by_cases` + `ite_eq_left` /
  `ite_eq_right`.
- The `toDecidableLE` and `lt_iff_le_not_ge` fields of `LinearOrder`
  require explicit construction (Lean 4.35 changed the `LinearOrder`
  API; `lt_iff_le_not_ge` replaced the older `lt_iff_le_not_le`).

### Neutral

- The order is lexicographic (row-major), matching the paper's
  Definition 4.7. It is not the same as the order used in Mathlib's
  `Pi.instLinearOrder` (which is component-wise). But for `κ`, any
  total order works: the choice of order only determines *which*
  representative is chosen per orbit, not the validity of the
  canonicalization theorem.

## References

- Paper §4, Def. 4.7 (order `s`).
- `ColumnarGSets/Core/Order.lean` (implementation).
- Related: [ADR-0004](0004-kappa-computable.md) (`κ` uses this order).
- Related: [ADR-0008](0008-chain-to-nat-list.md) (another workaround for
  the same class of computability problems).
