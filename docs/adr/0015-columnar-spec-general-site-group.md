# ADR 0015: `ColumnarSpec` — a general site group `P` (with `S_r` as a special case)

## Status
Accepted; **implemented 2026-12-01** (all steps of the migration plan below).

## Context

The framework is a columnar `G`-set: a chain is a `k × r` array
over an alphabet `A` (`k` layers, `r` Wyckoff sites), and the symmetry
group is a direct product `G = P × K`, with `P` acting on the sites
(columns) and `K` acting on the layers (rows) and on the atoms.

The formalization has, so far, only treated `P = S_r` in substance:

1. **The deep results are proved only for JAM.** Theorems 3.9 (`κ_eq_iff`),
   3.10 (`jamEquiv_iff_cols`) and 3.11 (`κ_eq_min_κS3`) live in the legacy
   root files, specialised to `r = 3`, `P = S₃`, `K = ℤ/2`,
   `A = Token Atom`. The general layer (`Core/`, `Orbits/`, `Canonical/`)
   has definitions and the equivalence relation, but no theorem beyond
   that.
2. **The Column Theorem is intrinsically an `S_r` statement.** "Two chains are
   `P`-equivalent iff they have the same multiset of columns" holds
   because `S_r` realises *every* rearrangement of the columns. For a
   proper subgroup `P < S_r` the column multiset is a necessary but not
   sufficient invariant.
3. **Geometric cells need `P < S_r`.** For a square cell with sites at the
   4 corners, the admissible relabellings are the symmetries of the
   square, `D₄ ≤ S₄` (order 8, not 24); for a rectangular cell they are
   the Klein group `V₄ ≅ ℤ/2 × ℤ/2 ≤ S₄` (order 4). JAM (`r = 3`, the 3
   Wyckoff positions of the honeycomb, `P = S₃`) is the special case in
   which the geometric symmetry group happens to be the whole `S_r`.
   Cells with several Wyckoff orbits (corners + edge midpoints + centre)
   give an action of `P` on `Fin r` that is not transitive, and possibly
   not faithful.
4. **The variants of a material are encoded as typeclass instances.**
   `Core/Action.lean` takes `[MulAction P (Fin r)] [MulAction K (Fin k)]
   [MulAction K A]`. Since PL and BU differ only in `MulAction Bool
   (Token Unit)`, both cannot exist as global instances at once; this is
   the root cause of the `abbrev`/`signFn2` workarounds (ADR-0002,
   ADR-0006).

### Alternatives considered

1. **Keep typeclass instances, add type synonyms per option**
   (`def PLToken := Token Unit`, …). Rejected: one synonym per option and
   per alphabet, with instance boilerplate for each; does not scale to the
   8 options nor to new materials.
2. **`P : Subgroup (Equiv.Perm (Fin r))`.** Rejected as the primary
   interface: it forces a faithful action, and loses the abstract group
   (e.g. `D₄` as `DihedralGroup 4`) and its computational presentation.
   It is still available as the special case `siteAct = P.subtype`.
3. **Bundle the actions as homomorphisms into permutation groups.**
   Accepted.

## Decision

### 1. The specification

New layer `Strata/Framework/`, namespace `Strata.Framework`.

```lean
structure ColumnarSpec where
  A : Type                       -- atom alphabet
  r : ℕ                          -- number of sites (columns)
  k : ℕ                          -- number of layers (rows)
  P : Type                       -- site group
  K : Type                       -- layer / atom group
  [instGroupP : Group P]
  [instGroupK : Group K]
  siteAct  : P →* Equiv.Perm (Fin r)   -- site relabellings (any P, not only S_r)
  rowAct  : K →* Equiv.Perm (Fin k)   -- layer reversal, etc.
  tokenAct : K →* Equiv.Perm A         -- sign flip (buckled) or trivial (planar)
```

The action of `P × K` on `Core.Chain A r n` is defined from the three
homomorphisms (`g • c = fun i j => tokenAct g.2 (c (rowAct g.2⁻¹ i) (siteAct g.1⁻¹ j))`),
on a type synonym `Chain S := Core.Chain S.A S.r S.k`, so that several
specs over the same alphabet coexist. Material variants (PL, BPL, BU, BBU,
options 5–8, square, rectangular cells, …) are **values** of type
`ColumnarSpec`.

Validity is a set of admissible rows `R : Set (Fin r → A)`, required to
be invariant under `P` and `K`; the valid chains `X S R k` are the chains
all of whose rows lie in `R`, a `SubMulAction`.

### 2. Two views of a chain

- **Row view** `Chain ≃ (Fin k → Row)`: validity is row-local.
- **Column view** `Chain ≃ (Fin r → Column)`, `Column := Fin k → A`: `P`
  acts only on the domain `Fin r`, and `K` acts diagonally on the colour
  set `Column`. This is a *power-group* (de Bruijn) action: orbits of
  colourings of the sites, up to site symmetries `P` and colour symmetries
  `K`.

### 3. Results, stratified by hypothesis on `P`

| Level | Hypothesis | Result | Replaces |
|---|---|---|---|
| H0 | any finite `G` acting on a finite linearly ordered `X` | `κ` = orbit minimum; `κ_eq_iff`; `κComputable_eq_κ` when `elems` lists `G` | `Canonical.lean` |
| H0 | any `P`, `K` | orbit of `P × K` = ⋃ over `K` of `P`-orbits; `κ a = min_{t ∈ K} κ_P (t • a)` | `jamEquiv_iff_orbit_union`, `κ_eq_min_κS3` |
| H0 | any `P`, `K` | `a ~ b → cols a = t • cols b` for some `t ∈ K` (necessary condition) | half of `jamEquiv_iff_cols` |
| H0 | any `P`, `K` | **Fixed points by cycles**: `|Fix(p, t)| = ∏` over the cycles of `(i, j) ↦ (rowAct t i, siteAct p j)` on `Fin k × Fin r` of `|Fix_A(tokenAct t ^ L)|`; with a row set `R`, the product is over the cycles of `rowAct t` on `Fin k` of `|Fix_R((p, t)^L)|` | numerical Fixed-Point Table |
| H1 | `siteAct` surjective (`P` realises all of `S_r`) | `a ~ b ↔ ∃ t, cols a = cols (t • b)` (sufficiency); `κ_P` = sort the columns | `jamEquiv_iff_cols`, `ListPermEquiv` |
| H2 | `P` cyclic / dihedral on a cycle of sites | `κ_P` = least rotation (Booth) / least rotation-or-reflection | new (square, hexagonal cells) |

H1 needs the bridge "`univ.val.map f = univ.val.map g` (as multisets) →
`∃ σ : Equiv.Perm (Fin r), f = g ∘ σ`" for arbitrary `r`, which
generalises `ListPermEquiv.exists_perm_of_list_perm_3`. No such lemma was
found in the pinned Mathlib; it is the natural upstream contribution.

Converse remark (to be stated as a lemma): if `Column` has at least `r`
elements, then "equal column multisets ⇒ same `P`-orbit" holds for all
chains **iff** `siteAct` is surjective. So the Column Theorem is exactly the
`S_r` case, and for `P < S_r` the complete invariant is the `P`-orbit of
the column assignment `Fin r → Column` (a necklace/bracelet-type object).

### 4. Instances

- `Instances/JAM/`: `P = Equiv.Perm (Fin 3)`, `siteAct = MonoidHom.id`,
  `K = ℤ/2` (or `Bool` for computation, ADR-0001), `rowAct` = reversal,
  `tokenAct` trivial (PL, BPL) or `Token.sign` (BU, BBU). The current
  theorems become corollaries of H0/H1.
- `Instances/Square/` (new, first non-`S_r` instance): `r = 4` corners,
  `P = DihedralGroup 4`, `siteAct` the action on the corners.
- `Instances/Rect/`: `P = ℤ/2 × ℤ/2`.
- A trivial instance in `Test/` to keep the framework honest (done:
  `Test/BinaryWords.lean`, 2026-12-01).

### 5. Computation

The computable layer (`κComputable`, `Burnside/Marks.lean`,
`Burnside/Enumeration.lean`) stays separate. `κComputable_eq_κ` makes the
`native_decide` checks consequences of proved statements instead of
standalone computations.

## Consequences

### Positive
- The framework covers geometric cells whose symmetry group is a proper
  subgroup of `S_r`; JAM becomes one instance among others.
- PL/BPL/BU/BBU coexist as values; the instance-clash workarounds
  (ADR-0002, ADR-0006) are no longer needed for proofs.
- The fixed-point-by-cycles lemma is the route to the algebraic proof of
  the Closed-Form Theorem for all `n` (ROADMAP §A), for every instance at once.
- Burnside (Mathlib's `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`)
  and `MulAction.orbitRel` are reused instead of re-proved.

### Negative
- A large refactor: the legacy theorems must be re-proved in general
  form before the legacy files can be deprecated.
- `MulAction` built from bundled homomorphisms needs a type synonym per
  spec to avoid instance diamonds; some `show`/`change` noise is expected.

### Neutral
- Supersedes the migration plan of ADR-0012 (the target is `Framework/`
  + `Instances/`, not `Core/` + `Instances/JAM/`), and the
  `OptionType` mechanism of ADR-0002 (planar/buckled becomes a choice of
  `tokenAct`). Those ADRs are marked superseded when this one is accepted.

## Lessons from the implementation

- A concrete spec must be a `def`, not an `abbrev`. Otherwise instance
  search reduces `(jamSpec Atom o).P` to `Equiv.Perm (Fin 3)`, and the
  framework instances (keyed on `S.P × S.K`) no longer match. Concrete
  specs therefore provide their own `Fintype` / `DecidableEq` instances
  for `A`, `P` and `K`, plus `rfl` lemmas that unfold them in proofs.
- `native_decide` needs Mathlib's `Fintype` instances, not the legacy
  copies in `GroupAction.lean` (no IR). (Historical: no `native_decide`
  is left since 2026-12-01.)

## Migration plan

0. DONE: Keep the build green (`MarksTable.lean` fixed).
1. DONE: `Framework/Spec.lean`: `ColumnarSpec`, the action, row/column views,
   `RowSystem` as a `SubMulAction`, `RowSystem.generated` (row systems
   from base rows). `Framework/Involution.lean`: `ℤ/2 →* G` from an
   involution.
1b. DONE: `Instances/JAM/Spec.lean`: JAM as `jamSpec Atom o`; the four binary
   options with rows generated by one base row each, cross-checked
   against `ValidRows.lean`; `toLegacy_smul` (the framework action is the
   legacy action; removed with the legacy files, ADR-0012).
2. DONE: `Framework/Canonical.lean`: `κ` for any finite group action on a
   linear order; `κ_eq_iff` (the Canonical Form Theorem), `κList_eq_κ` (correctness of the
   computable `κ`).
3. DONE: `Framework/Product.lean`: `κ_prod` (the Product Theorem for any `P`, `K`),
   `κ_prod_Z2`; order on `S.Chain n`. `Instances/JAM/Canonical.lean`:
   the Canonical Form and Product Theorems for JAM as corollaries (`κ_eq_iff_jamEquiv`,
   `κ_eq_min_κP`).
4. DONE: `Framework/Cycles.lean`: `card_semiconj` (maps intertwining a
   permutation with a map, counted by cycles). `Framework/FixedPoints.lean`:
   `card_fixed_chains` (`|Fix(p,t)| = ∏_O #{w ∈ R | (p,t)^|O| • w = w}`)
   and `burnside_cycles` (Burnside with the cycle formula, any spec).
5. DONE: `Framework/Bridge.lean`: equal multisets of values ⇔ permutation,
   any finite domain (case-free, via fibers). `Framework/Columns.lean`:
   `equiv_iff_cols` (the Column Theorem, any `r`) and
   `fullySymmetric_iff_cols_complete` (the column multiset is a complete
   `P`-invariant iff `P = S_r`, given `r` distinct atoms).
   `Instances/JAM/Columns.lean`: `jamEquiv_iff_cols` as a corollary.
6. DONE: the Canonical Form, Column and Product Theorems for `jamSpec` as corollaries of the general results
   (`κ_eq_iff_jamEquiv`, `κ_eq_min_κP` in `Instances/JAM/Canonical.lean`,
   `jamEquiv_iff_cols` in `Instances/JAM/Columns.lean`). The legacy files
   were removed instead of deprecated (ADR-0012, 2026-12-01).
7. DONE: `Instances/Square/` (`D₄ ≤ S₄`) and `Instances/Rectangle/`
   (`D₂ ≤ S₄`): the first `P < S_r` instances, through flip specs
   (`Framework/Flip.lean`), with orbit counts for every `n`, the failure of
   the Column Theorem, subgroup classifications and tables of marks.

## References

- N. G. de Bruijn, *Pólya's theory of counting* (power-group enumeration).
- `Strata/Core/Action.lean`, `ColumnMultisets.lean`,
  `KappaOptimal.lean`, `ListPermEquiv.lean`.
- Related: [ADR-0002](0002-planar-buckled-distinction.md),
  [ADR-0006](0006-local-abbrev-for-native-decide.md),
  [ADR-0007](0007-list-perm-equiv-contribution.md),
  [ADR-0012](0012-legacy-migration-pending.md).

## Changelog

- 2026-12-16: `Core/Action.lean` and `Canonical/Computable.lean` were removed; `Burnside/Marks.lean` is now `Instances/JAM/Marks.lean` (ADR-0021).
