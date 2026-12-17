# ADR 0004: Computable `kappa` with `foldr` over explicit list

## Status
Superseded by [ADR-0021](0021-retire-instance-layer-shared-tokens.md) (2026-12-16)

## Context

The canonical representative `κ(a)` is defined as
the minimum of the orbit of `a` under the total order `s`:

$$
\kappa(a) = \arg\min_{x \in \mathrm{Orb}(a)} s(x).
$$

The natural formalization in Lean uses `Finset.min'`:

```lean
def κ (a : Chain o Atom k) : Chain o Atom k :=
  Finset.min' (orbitFinset a) (orbitFinset_nonempty a)
```

where `orbitFinset a = (Finset.univ : Finset G).image (· • a)`.

**The problem**: `Finset.min'` is `noncomputable` in Mathlib4 (it uses
`Classical.choose` over `Nonempty`). This blocks `native_decide` on `κ` and
on all downstream computations (`numOrbitsPL`, `fixCountPL`, etc.).

**Alternatives considered**:

1. **Keep `Finset.min'` and mark everything `noncomputable`.** Rejected:
   blocks numerical validation.
2. **Use `Finset.min` instead of `Finset.min'`.** Rejected: `Finset.min`
   also uses `Classical.choose` internally.
3. **Implement the minimum with `foldr` over an explicit list.** Accepted.

## Decision

Define a computable version of `κ` using `foldr` over the explicit list
`allElems` (the 12 elements of `JAMP × JAMK`):

```lean
def κComputable (elems : List (P × K)) (a : Chain A r n) : Chain A r n :=
  elems.foldr (fun g acc => if chainLexLe (g • a) acc then (g • a) else acc) a
```

This function is computable if:
- `elems` is an explicit list (no `Finset`).
- `chainLexLe` is computable (see ADR-0003).
- The group action is computable (see ADR-0001).

The literal version `κ` remains available (using `Finset.min'`) for
theoretical statements (the Canonical Form Theorem, uniqueness). The computable version
`κComputable` is used for numerical computations.

## Consequences

### Positive

- `native_decide` works on `κComputable`, and therefore on `numOrbitsPL`,
  `fixCountPL`, and all downstream computations.
- The implementation is straightforward: `foldr` with a `min`-like
  accumulator.
- The two versions (`κ` and `κComputable`) are provably equal, via
  `foldr_mem` and `foldr_le` (see `Canonical/Computable.lean`).

### Negative

- Two versions of `κ` coexist. This is a minor code duplication, mitigated
  by the equality proof.
- The computable version requires an explicit list `elems`, which must be
  complete (contain all group elements). For `JAMP × JAMK`, `allElems` has
  12 elements (see ADR-0001).

### Neutral

- The `foldr`-based implementation is not asymptotically different from
  `Finset.min'`: both are `O(|G| · k) = O(12k)`. The difference is
  computability, not complexity.

## References

- `Strata/Framework/Canonical.lean` (literal `κ`, `κList_eq_κ`).
- `Strata/Canonical/Computable.lean` (computable `κComputable`).
- `Strata/Instances/JAM/Instances.lean` (`allElems`).
- Related: [ADR-0003](0003-chain-lexicographic-order.md) (order used by `κ`).

## Changelog

- 2026-12-01: correctness proved. `κComputable` is the general `κList` by definition (`κComputable_eq_κList`, `rfl`), so `κComputable_eq_κ` follows from `κList_eq_κ`; for JAM, `κComputable_allElems_eq_κ`. File paths in the references: the literal `κ` now lives in `Strata/Framework/Canonical.lean`.
