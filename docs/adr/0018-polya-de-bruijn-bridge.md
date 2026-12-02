# ADR 0018: The bridge to Pólya–de Bruijn: a columnar `G`-set is a power action

## Status
Accepted (2026-12-02). Phase 1 implemented (2026-12-02); phase 2 open.

## Context

ADR-0017 §4 left an open direction: a columnar `G`-set is the `G`-set of
maps `Fin k × Fin r → A`, with `G` acting on the indices (layers × sites)
and on the values (atoms). That is the **power action** (the exponential
action of de Bruijn's power-group enumeration, the action behind Pólya
counting): a group `G` acting on a domain `D` and on a set of colours `C`
acts on the colourings `f : D → C` by

  `(g • f)(d) = g · f(g⁻¹ · d)`.

The polytype-counting literature Strata positions against (McLarnan 1981,
Iglesias 1981, Salzmann et al. 2026) works in that language: necklaces,
power groups, cycle indices. Strata already has its combinatorial core,
`card_semiconj` (`Framework/Cycles.lean`): the maps `c : ι → Y` with
`c ∘ τ = f ∘ c` are counted by the cycles of `τ`. What is missing is the
statement that ties the two: the power action, its fixed-point formula,
and an equivariant bijection from the chains of a spec.

Two views of the same chains are power actions:

1. **Cells view**: domain `Fin k × Fin r` (layers × sites), colours `A`
   (atoms), `G` acting on the domain by `layerAct k × siteAct` and on the
   colours by `atomAct`. All chains, no validity.
2. **Rows view**: domain `Fin k` (layers), colours the valid rows `R`,
   `G` acting on the domain by `layerAct k` and on the colours by its
   action on rows. The valid chains of a row system.

The rows view is the one the Closed-Form Theorems use (`card_fixed_chains`,
`burnside_cycles`); the cells view is the one in the literature (each
site of each layer gets a colour).

Alternatives considered:

- **Typeclass instances** (`[MulAction G D] [MulAction G C]` and an action
  on `D → C`): rejected, it clashes with Mathlib's pointwise `Pi.mulAction`
  and `arrowAction` on the same type. As in `ColumnarSpec` (ADR-0015), the
  actions are homomorphisms in a structure and the colourings a type
  synonym.
- **Reuse `ColumnarSpec` with `r = 1`**: a spec with one site already is a
  power action on `Fin k`, but `k` is fixed to the layers and the domain is
  always `Fin k`; the literature needs any finite domain (cells, cycles of
  a cell). A separate structure keeps the domain general.

## Decision

### Phase 1: the power action, its counting, and the bridge

`Strata/Framework/Polya.lean`:

```lean
structure PowerSpec where
  G : Type
  [instGroup : Group G]
  D : Type          -- domain (positions)
  C : Type          -- colours
  dom : G →* Equiv.Perm D
  col : G →* Equiv.Perm C

def PowerSpec.Fun (P : PowerSpec) : Type := P.D → P.C
instance : MulAction P.G P.Fun   -- (g • f) d = col g (f ((dom g)⁻¹ d))
```

Results:

- `smul_eq_self_iff`: `g • f = f ↔ Semiconj f (dom g) (col g)`.
- **`card_fixed`** (de Bruijn): for finite `D`,
  `|Fix(g)| = ∏ over the cycles O of dom g of #{c ∈ C | col (g^|O|) c = c}`.
- **`card_fixed_of_col_eq_one`** (Pólya): if `col g = 1`,
  `|Fix(g)| = |C| ^ #cycles(dom g)`.
- **`burnside`**: `|C^D / G| · |G| = Σ_g ∏_O #{c | col (g^|O|) c = c}`.

The bridge, for a spec `S` and a row system `R`:

- `ColumnarSpec.cellAct S k : S.G →* Perm (Fin k × Fin S.r)`
  (`layerAct k × siteAct`), `ColumnarSpec.toPower S k`,
  `ColumnarSpec.powerEquiv : S.Chain k ≃ (S.toPower k).Fun`,
  `powerEquiv_smul`; **`card_orbits_toPower`**: the chains and the
  colourings of the cells have the same number of orbits.
- `RowSystem.toPower R k` (domain `Fin k`, colours `R`),
  `RowSystem.powerEquiv : R.chains k ≃ (R.toPower k).Fun`,
  `powerEquiv_smul`; **`card_orbits_toPower`**; and `burnside_cycles`
  re-derived from `PowerSpec.burnside` (`burnside_cycles_via_power`), so the
  Closed-Form Theorems are de Bruijn's formula applied to the rows view.

### Phase 2 (later): weights

Pólya's theorem proper counts orbits by **content** (how many positions
get each colour), through the cycle index. For stacks, the content is the
composition (how many layers of each type, how many atoms of each
species). Planned as a weighted fixed-point formula on `PowerSpec`, with
`G` preserving a weight `w : C → M`. Not part of phase 1.

## Consequences

### Positive
- Every count of Strata is stated, through the bridge, in the language of
  the polytype literature; the article can say exactly where Strata sits.
- New geometries whose natural description is "colourings of a finite set
  of positions" (cells, supercells) can be written as a `PowerSpec` first.
- The Mathlib PR (ROADMAP) gets a natural home: the power action and
  de Bruijn's formula are general, not specific to stacks.

### Negative
- A second structure next to `ColumnarSpec`; the bridge must be kept in
  step if `ColumnarSpec` changes.

### Neutral
- No existing statement changes; the bridge only adds equivalences and
  re-derivations.

## References

- `Strata/Framework/Polya.lean`, `Strata/Framework/Cycles.lean`
  (`card_semiconj`), `Strata/Framework/FixedPoints.lean`
  (`card_fixed_chains`, `burnside_cycles`), `Strata/Framework/OrbitCount.lean`
  (`card_orbits_eq_of_surjective`).
- N. G. de Bruijn, "Pólya's theory of counting" (1964) and "Enumeration of
  mapping patterns" (1972); T. McLarnan, Z. Kristallogr. 155 (1981).
- Related: [ADR-0017](0017-scaffold-group-restriction-slots.md) §4,
  [ADR-0016](0016-one-group-three-homomorphisms.md),
  [ADR-0015](0015-columnar-spec-general-site-group.md).
