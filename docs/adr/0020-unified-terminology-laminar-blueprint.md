# ADR 0020: One vocabulary for the article, Strata, canonJAM and Laminar

## Status
Accepted (2026-12-03). Strata renamed (four commits, `cf37027`, `448a17d`,
`7f60746`, `7d36b8f`); the Laminar blueprint written.

## Context

Laminar (Rust) is meant to be built on Strata: its concepts are Strata's
definitions and its numbers Strata's theorems. Translating between the
article (mathematical notation), Strata (Lean), canonJAM (Python) and
Laminar (Rust) is only light if the four use the same words. Strata itself
did not:
- the stack object was `Chain`, but other names said `Stacks`, `SubStack`,
  `Layered`, `Periodic`, `Hetero`;
- `feseLayer` was a group, not a layer;
- `atomAct` acted on tokens, while JAM's `Token Atom` uses "atom" for the
  species;
- `colAct` and `siteAct` named the same action;
- `k` was both the number of layers and the period, `κ` both the
  canonical form and the swap of choices, `P` both the site group and the
  counting polynomial, `H` both a subgroup and the group of a periodic
  option;
- name families had no pattern (`squareSpec`/`sqRow`,
  `tprofile`/`kprofile`, `cpHeteroGen`/`genHetero`).

Alternatives:
- One level of words only (layer and stack for everything): simpler, but
  it loses the distinction between the material and its description,
  which is the line between formalism and syntax, and it clashes with
  canonJAM and Laminar, which already say row and chain.
- Deprecated aliases for the old names: safer for third parties, but
  Strata has none, and aliases would keep the old words in sight.

## Decision

1. [`docs/NOTATION.md`](../NOTATION.md) is the vocabulary.
   - **Two levels:**
     - physical: site, species, layer, stack, material;
     - written: column, token, row, chain, canonical form.
   - **One letter per meaning:**
     - `n` layers, `k` period;
     - `Γ`, `ρ`, `χ` for a periodic option;
     - `κ` only the canonical form;
     - `N` the count, `N_n(X)` by composition, `p_j` power sums.
   - **Tables of concepts** with columns for article, Spanish, English,
     Strata, canonJAM and Laminar, and the rename table.
2. Strata follows it, by direct renames (no aliases), one commit per group:
   - actions: `atomAct → tokenAct`, `colAct → siteAct`; `layerFlip` dropped
     for `flipLayers`, now in `Framework/Involution.lean`;
   - levels: `cpChains`, `SubChain`, `HeteroChain`, `PeriodicChain`,
     `RowChain`, `feseLayerGroup`;
   - families: `sqSpec`, `vSqSpec`, `profileTwoKinds`, `profileKinds`,
     `cpHetero`, `genPolyHetero`, `cpPolyHetero_closed`,
     `polarPolyHetero_closed`;
   - letters: `k → n` for layers in `Core/`, `Framework/`, `Orbits/`,
     `Canonical/`, `Alphabets/`, `Instances/`; `H → Γ`, `κ → χ` for periodic
     options; `P → N` in docstrings and docs.
3. [`docs/laminar/BLUEPRINT.md`](../laminar/BLUEPRINT.md) says how to build
   Laminar on Strata, in that vocabulary:
   - a generic core (`Spec`, `RowSystem`, `Chain`, `kappa`, profiles,
     adjacency, periodic chains, kinds), each item with its Strata module
     and theorem;
   - the instances;
   - seven stages, each with tests against Strata's values.

   The reference data come from an export script kept outside the
   repository, which evaluates Strata's definitions and checks them
   against the proved tables.

## Consequences

### Positive
- A name says its level: a reader of the article, the Lean code or the
  Rust code meets the same word for the same thing.
- Laminar's assistant has one place to start (the blueprint) and one rule
  for names (the notation).

### Negative
- Every old name in notes, slides or messages outside the repository is
  stale.
- The periodic files of `Test/` keep the period as `n + 1` (so that
  `ZMod (n + 1)` is `Fin (n + 1)`); this exception is written down in
  `NOTATION.md`.

### Neutral
- canonJAM and Laminar are not edited from here; their columns in
  `NOTATION.md` give current and target names.

## References

- `docs/NOTATION.md`, `docs/laminar/BLUEPRINT.md`.
- ADR-0015, ADR-0016 (specs as values; one group, three actions).
