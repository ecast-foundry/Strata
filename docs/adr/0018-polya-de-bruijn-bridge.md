# ADR 0018: The bridge to Pólya–de Bruijn: a columnar `G`-set is a power action

## Status
Accepted (2026-12-02). Phases 1–4 implemented (2026-12-02).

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
   colours by `tokenAct`. All chains, no validity.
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
  `ColumnarSpec.powerEquiv : S.Chain k ≃ (S.toPower n).Fun`,
  `powerEquiv_smul`; **`card_orbits_toPower`**: the chains and the
  colourings of the cells have the same number of orbits.
- `RowSystem.toPower R k` (domain `Fin k`, colours `R`),
  `RowSystem.powerEquiv : R.chains k ≃ (R.toPower k).Fun`,
  `powerEquiv_smul`; **`card_orbits_toPower`**; and `burnside_cycles`
  re-derived from `PowerSpec.burnside` (`burnside_cycles_via_power`), so the
  Closed-Form Theorems are de Bruijn's formula applied to the rows view.

### Phase 2: counting by content

Pólya's theorem proper counts orbits by **content**: how many positions
get a colour of a given kind. For stacks, the content is the composition
(how many layers of each type). Phase 2 does the case of two kinds, a
`G`-invariant set `T` of marked colours, with generating polynomials in
`ℕ[X]` (the coefficient of `X^m` is the number of orbits with `m` marked
positions); several kinds are the same argument with more variables.

`Strata/Framework/PolyaContent.lean`:

- **`sum_fixedBy_weight`** (weighted Burnside, any action): for a
  `G`-invariant weight `W : X → M` (`M` an additive commutative monoid),
  `Σ_g Σ_{x ∈ Fix(g)} W x = |G| • Σ_{orbits Ω} W Ω`. From Mathlib's
  `sigmaFixedByEquivOrbitsProdGroup`, which keeps the orbit (by `rfl`).
- `PowerSpec.content T f = #{d | f d ∈ T}`, invariant under `G`.
- **`sum_fixed_content`** (weighted de Bruijn): for `g ∈ G`,
  `Σ_{f ∈ Fix(g)} X^content(f) = ∏_O (a_T(g^|O|) X^|O| + a_N(g^|O|))`, where
  `a_T`, `a_N` count the marked and unmarked colours fixed by `g^|O|`.
- **`content_poly`**: `|G| · Σ_Ω X^content(Ω) = Σ_g ∏_O (…)`, and
  `coeff_content_poly`: the coefficient of `X^m` is the number of orbits
  with content `m`.

Instance (`Strata/Instances/JAM/Heterostacks.lean`): stacks mixing 1H
layers `[+0, *j, (+k−k)]` (MoS₂-type) and Janus 1H layers
`[+0, *j, (+k−l)]` (MoSSe-type) on the buckled JAM spec over three
species, counted by the number of Janus layers. The extremes are BPL
(no Janus layer) and BBU (all Janus). Expected:
`12 · N_n(X) = (12X+6)ⁿ + (12X²+6)^⌊n/2⌋ · (6^(n mod 2) + 3 · 0^(n mod 2))`
(for `n = 2`: `5 + 12X + 16X²`).

Implemented (2026-12-02). Besides the results above, `PolyaContent.lean`
has the cycle lemmas the instance needs: `card_marked_eq_sum_cycles`
(an intertwining map is marked on a whole cycle or nowhere on it),
`prod_cycles_involution` (products over the cycles of an involution),
`card_fixed_rev` (`Fin.rev` fixes `n % 2` points), `prod_cycles_rev`,
`prod_cycles_one`. In `Heterostacks.lean`: `heteroPoly` (every `n ≥ 1`),
`heteroPoly_two` (`16X² + 12X + 5`), `heteroPoly_three`
(`144X³ + 222X² + 108X + 21`), and `hetero_no_janus` (no Janus layer: the
BPL count, every `n ≥ 1`). The twelve group elements enter through a
two-kind profile (`profileTwoKinds`), checked by the kernel on the group.

The instance file is general in the two kinds (`twoGen`,
`twelve_mul_twoGen`: any two base rows of the buckled JAM spec over three
species that no symmetry relates), with a second instance, MoS₂/WS₂
(`tmdPoly`: `12 N_n = (6X+6)ⁿ + c_n (6X²+6)^⌊n/2⌋`, `c_n = 4` for even `n`
and `6X + 6` for odd `n`; `P₂ = 5X² + 6X + 5`, `P₃ = 21X³ + 57X² + 57X + 21`,
palindromic because exchanging the metals is a bijection).

The two-kind formula is general (`Strata/Framework/TwoKinds.lean`,
`ColumnarSpec.card_mul_twoGen`): any flip spec (`IsFlip`), any two base
rows that no symmetry relates. JAM is a flip spec (`jam_isFlip`). For the
PbO-type cell (group of order 64) the profile is computed from explicit
lists of the orbits (`orbitFix_eq_list`, `reach_of_card`,
`profileTwoKinds_eq_list`): `orbitFix` runs over the group, four times per element,
which takes the kernel past 8 GB. `Strata/Instances/PbO/Heterostacks.lean`:
FeSe/FeTe (`feTePoly`: `16 N_n = (4X+4)ⁿ + 2(2X+2)ⁿ + c_n (4X²+4)^⌊n/2⌋`,
`c_n = 6` even, `8X + 8` odd; `P₂ = 3X²+3X+3`, `P₃ = 7X³+17X²+17X+7`;
`fete_no_te`: no FeTe layer gives `orbits_fese`) and FeSe/Janus FeSeTe
(`seTePoly`: `16 N_n = (8X+4)ⁿ + 2(4X+2)ⁿ + c_n (8X²+4)^⌊n/2⌋`, `c_n = 6`,
`8`; `P₂ = 9X²+6X+3`, `P₃ = 40X³+64X²+30X+7`).

### Phase 3: Pólya's theorem with weights, several kinds

`Strata/Framework/PolyaWeight.lean`: every colour carries a weight `w c`
in a commutative semiring, kept by `G`; a colouring weighs `∏_d w (f d)`.

- `prod_weight_eq_prod_cycles`: an intertwining map has one weight per
  cycle.
- **`PowerSpec.sum_fixed_weight_pow`** (de Bruijn with weights),
  **`PowerSpec.polya_weight`**:
  `|G| · Σ_Ω W(Ω) = Σ_g ∏_O Σ_{c fixed by g^|O|} w(c)^|O|`.
- Several kinds: a `G`-invariant `κ : C → ι` and `w c = X_{κ c}` in
  `MvPolynomial ι ℕ`; `weight_kind` (a colouring weighs the monomial of its
  content `contentK`), **`kinds_poly`**, **`coeff_kinds_poly`**,
  `sum_fixed_kind` (`Σ_i a_i(h) X_i^L`).

`Strata/Framework/Kinds.lean`: stacks of several kinds of layers on any
flip spec, base rows `b : ι → Row` that no symmetry relates (`Distinct`):
`kGen`, `coeff_kGen`, **`card_mul_kGen`**
(`|G| · N_n = Σ_g kterm n (profileKinds g)`), `card_mul_kGen_eq`.

Instance `Strata/Instances/JAM/TMD.lean`: MoS₂, WS₂, MoSe₂, WSe₂ over four
species; every kind has the BPL profile and
`12 N_n = (6 p₁)ⁿ + c_n (6 p₂)^⌊n/2⌋` (`p₁`, `p₂` the power sums, `c_n = 4`
for even `n`, `6 p₁` for odd; `tmd4Poly`), `P₂ = 3 p₁² + 2 p₂`
(`tmd4Poly_two`). Two kinds (`PolyaContent.lean`, `TwoKinds.lean`) stay as
they are, in one variable.

### Phase 4: stacks on a substrate

`Strata/Framework/KindsSubstrate.lean`: a stack on a substrate is a pair
(substrate position, stack), the substrate positions the orbit of a row
`s`, only the stack weighed (`subGen`). Weighted Burnside on the pairs:
**`card_mul_subGen`**, `|G| · N_n = Σ_g s(g) · kterm n (profileKinds g)`,
`s(g) = orbitFix s g`. With the full group this is "registries
distinguished" (`Instances/PbO/Substrate.lean`); restricted to the elements
that keep `z` it is a substrate that cannot be turned over.
`profileKinds_eq_list` (`Kinds.lean`) computes the profile on explicit orbit
lists.

Instance `Strata/Instances/PbO/SubstrateStacks.lean`, FeSe substrate:

- turned over allowed (group of order 64), FeSe/FeTe:
  `4 N_n = (4p₁)ⁿ + (2p₁)ⁿ + c_n (4p₂)^⌊n/2⌋`, `c_n = 2` (even), `6p₁` (odd)
  (`subFeTePoly`); `N₁ = 3p₁`, `P₂ = 5p₁² + 2p₂`, with FeSe only the
  FeSe counts of `n + 1` layers;
- bulk substrate (`polar = ker ε`, order 32), four kinds FeSe, FeTe,
  Janus Se-up, Janus Te-up (the polarity is seen):
  `2 N_n = (4p₁)ⁿ + (2p₁)ⁿ` (`bulkPoly`), `N₁ = 3p₁`, `P₂ = 10p₁²`.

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
