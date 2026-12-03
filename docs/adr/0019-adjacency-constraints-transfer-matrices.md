# ADR 0019: Constraints between adjacent layers: transfer matrices

## Status
Accepted (2026-12-02). Phases 1 and 2 implemented (2026-12-02); phase 3,
geometric case, implemented (2026-12-02).

## Context

Every count in Strata so far is of **free** stacks: a chain is a sequence
of valid rows, and any row may follow any other. The polytype literature
counts **constrained** stacks:

- close packings: three positions A, B, C, and two adjacent layers never
  in the same position (no AA);
- physical stacking rules for layered materials: two identical layers not
  in the same registry, a Janus layer bonding only through one face, a
  spacer between two kinds;

and counts them **periodic** (polytypes: a period of `k` layers repeated
forever; McLarnan, Z. Kristallogr. 155 (1981); Iglesias (1981); Salzmann
et al., Acta Cryst. A82 (2026)). Without constraints Strata compares with
that literature only through the Hägg alphabet (`Test/Necklaces.lean`): a
stacking vector `±` between layers, which builds "no AA" into the alphabet
but turns periodicity into a **global** condition (`#+ − #−` divisible by
3; ROADMAP, open item "Periodic stacks: the closure condition"). In the
ABC alphabet it is the other way round: the constraint is **local**
(adjacent rows differ) and periodicity closes by itself. A brute-force
check (close packing, group `S₃ × ℤ/2` acting on A, B, C and turning
over) gives the primitive periodic counts `1, 1, 1, 1, 2, 3, 6, 7, 16, 21,
43, 63, 129` for `k = 2, …, 14`, the published table of close-packed
polytypes (McLarnan; OEIS A011768), now a theorem (phase 2).

The mathematical requirement: a relation `A` on rows (which rows may lie
directly on top of which), and the orbits of the chains whose consecutive
rows satisfy `A`, for every `n`, open and periodic, by Burnside.

Fixed points are no longer a power of a number of fixed rows. For `g`
that keeps the layers, a fixed constrained chain is a walk of length
`n − 1` in the graph `A` restricted to the rows fixed by `g`: its count is
`1ᵀ T_gⁿ⁻¹ 1`, `T_g` the **transfer matrix** of `A` on `Fix(g)`. For `g`
that reverses the layers (`c_i = g · c_{n−1−i}`), the chain is determined
by its lower half, a walk in `Fix(g²)`, with a condition at the middle:
`A(x, g·x)` at the last row `x` of the half for even `n`, the middle row
fixed by `g` for odd `n`. Periodic stacks give traces of products of
transfer matrices twisted by the action of `g` on rows.

Alternatives considered:

- **Encode the constraint in the alphabet** (Hägg symbols, differences
  between consecutive rows): works only when the relation comes from a
  group acting simply transitively (the torsor `A, B, C` under `ℤ/3`),
  breaks the symmetry of the rows, and turns periodicity into a global
  condition. Rejected as the general mechanism; kept as a check
  (`Test/Necklaces.lean`).
- **Dimer alphabet** (pairs of consecutive rows as letters): overlapping
  letters are themselves an adjacency constraint, and the group action on
  pairs duplicates the work. Rejected.
- **Matrices from Mathlib** (`Matrix (Fix g) (Fix g) ℕ`, `pow`, `trace`)
  versus **recursive walk counts**: statements in terms of matrices (the
  standard language, and what the literature writes), with recursive
  walk counts over explicit lists as the computable side the kernel
  evaluates, and a lemma tying them. Both are kept.

## Decision

### Phase 1: open stacks with an adjacency relation

`Strata/Framework/Adjacency.lean`:

```lean
/-- `A` is compatible with the group: an element that keeps the layers
keeps `A`; one that reverses them reverses it. -/
def IsAdjInvariant (ε : S.G →* Multiplicative (ZMod 2)) (A : S.Row → S.Row → Prop) : Prop :=
  ∀ g x y, A x y → if ε g = 1 then A (g • x) (g • y) else A (g • y) (g • x)

/-- The chains of `R` whose consecutive rows satisfy `A`: a sub-`G`-set. -/
def RowSystem.chainsAdj (R : RowSystem S) (A) (hA : IsAdjInvariant ε A)
    (hε : S.IsFlip ε) (n : ℕ) : SubMulAction S.G (S.Chain n)
```

Results:

- `card_fixed_adj_keep`: `ε g = 1` ⇒ `|Fix(g)| = Σ_{x,y} (T_g ^ (n−1)) x y`,
  `T_g` the matrix of `A` on the valid rows fixed by `g`.
- `card_fixed_adj_rev`: `ε g ≠ 1` ⇒ for `n = 2m`,
  `Σ_{x,y ∈ Fix(g²)} (T_{g²} ^ (m−1)) x y · [A y (g • y)]`; for `n = 2m + 1`,
  `Σ_{x ∈ Fix(g²), y ∈ Fix(g)} (T_{g²} ^ m) x y` (the middle row fixed by
  `g`, adjacent to the last row of the half).
- **`burnside_adj`**: `|X_n^A / G| · |G| = Σ_g` of the above.
- `walks`, `walks_eq_matrix`: the walk counts by recursion over explicit
  lists, equal to the matrix entries (for the kernel).

Instances:

- `Strata/Instances/ClosePacked/` (new): one site, rows `A, B, C`, group
  `S₃ × ℤ/2` (in-plane symmetries permuting the three positions, turning
  over), `A = (· ≠ ·)`. Open stacks: `1, 1, 2, 3, 6, 10, 20, 36, 72, 136`
  for `n = 1, …, 10`, and a closed form for every `n`.
- JAM with a physical rule, chosen with the user (for instance, two
  identical 1H layers never in the same registry).

**Implemented (phase 1).** `Framework/Walks.lean`: `Chained A d`, the walk
count `walksTo A P n x` by recursion (the transfer matrix applied `n`
times), `sum_chained`/`card_chained` (chained sequences = walks) and
`sum_walksTo_of_ne` (for `≠`, `|P| (|α| − 1)ⁿ`). `Framework/HalfWalks.lean`:
`keepEquiv`, `revHalfEven`, `revHalfOdd` (the lower half of a map that
intertwines the reversal). `Framework/Adjacency.lean`: `IsAdjInvariant`,
`chainsAdj`, `fixedAdjEquiv`, `burnside_adj`, `card_fixed_adj_keep`,
`card_fixed_adj_rev_even`, `card_fixed_adj_rev_odd`; for `≠`,
`neTerm`, `card_fixed_ne`, `burnside_ne` and `FlipSpec.burnside_ne`: the
count is a function of the same profile `([ε g = 1], |Fix g|, |Fix g²|)`
as free stacks:

- keep: `a (a − 1)ⁿ⁻¹`;
- reverse, `n = 2m`: `(b − a)(b − 1)ᵐ⁻¹`; `n = 2m + 1`: `a (b − 1)ᵐ`.

`Instances/ClosePacked/Stacks.lean`: three sites (the positions), one-hot
rows, `S₃ × ℤ/2`; `cp_profile` (by `decide`), **`cp_count`**:
`4 N_{n+1} = 2ⁿ + 0ⁿ + 2^(⌊n/2⌋ + 1)` for every `n`, and `cp_values`
(`1, 1, 2, 3, 6, 10, 20, 36, 72, 136`). The `Matrix` statement
(`walks_eq_matrix`) is left for when a non-`≠` relation needs it; the
JAM rule waits for the choice with the user.

### Phase 2: periodic stacks (polytypes)

Positions `ℤ/k`, the group `D_k` (or `ℤ/k` for polar layers) times the
group of the cell, `A` imposed on every pair `(i, i + 1)` including
`(k − 1, 0)`. For a rotation by `s` (`d = gcd(s, k)`) combined with `g`,
a fixed periodic stack is determined by a block of `d` rows; its count is
a trace of a product of the transfer matrix and the permutation of rows by
a power of `g`; reflections give the open-stack half formulas above with
two middle conditions. File `Strata/Framework/AdjacencyPeriodic.lean`;
instance: close-packed polytypes, primitive counts by Möbius inversion
over the divisors of `k`, checked against McLarnan's table. This closes
the ROADMAP item on the closure condition: in the ABC alphabet there is
none.

**Implemented (phase 2).** `Framework/PeriodicWalks.lean`: periodic
sequences `ℤ → Y`; `twistedEquiv` (a chained sequence with
`e (n + D) = τ (e n)` is a block of `D` rows with `A (b (D−1)) (τ (b 0))`);
`reflEquiv0`, `reflEquiv1`, `reflShift`, `reflPeriod`, `reflMove` (a
reflection, its axis moved through a layer or through a gap, is an open
chain that intertwines the reversal); `card_refl_vertex_vertex`,
`card_refl_vertex_edge`, `card_refl_edge_edge` (walks in `Fix(h²)`).
`Framework/Walks.lean` adds `card_chained_ends`, `walksTo_congr` and the
`≠` walk counts `walksTo_ne_point`, `sum_walksTo_ne_sets`,
`sum_walksTo_ne_close` (`b W_L = (b − 1)^L − (−1)^L`, `gW`).
`Framework/AdjacencyPeriodic.lean`: `PeriodicChain Y ρ` (`ρ : G →* D_k`),
`IsAdjInvariantP`, `chainsP`, `burnside_periodic`; rotations by `s`
(`D = gcd(s, k)`, `q = k/D`, `t` with `t·(s/D) ≡ 1 mod q`): `rotReduce`
(values in `Fix(g^q)`, `e (n + D) = g^t e n`), `card_fixed_rot`, and for `≠`
**`card_fixed_rot_ne`**: `(m − 1)^D + (−1)^D (f − 1)`, `m = |Fix g^q|`,
`f = |Fix g|`; reflections: `fixedReflEquiv`, **`card_fixed_refl_ne`**
(`reflNe`: `k = 2L + 1`: `f (b − f) W_L`; `k = 2L` through two layers:
`f² W_L + (−1)^L f`; through two gaps: `(b − f)² W_{L−1} + (−1)^{L−1}(b − f)`,
`b = |Fix g²|`); **`burnside_periodic_ne`**.
`Instances/ClosePacked/Polytypes.lean`: `D_k × S₃` on `A, B, C`;
**`cpPoly_values`** (`0, 1, 1, 2, 1, 4, 3, 8, 8, 18, 21, 48, 63, 133` for
`k = 1, …, 14`, the kernel evaluating `12k` closed-form terms) and
**`cpPoly_eq_sum_primitive`**: these are the divisor sums of McLarnan's
primitive counts. Polar layers (`ℤ/k × S₃`, `dihRot`): the ZnS
polytypes, **`polarPoly_values`** (`0, 1, 1, 2, 1, 4, 3, 8, 11, 20, 31, 64,
105, 202`) and **`polarPoly_eq_sum_primitive`** (McLarnan's ZnS table,
OEIS A011957); both groups go through one proof over any `H →* D_k`
(`genPoly_of_sum`). Closed forms for every `k` (**`cpPoly_closed`**,
**`polarPoly_closed`**): `12k · N(k) = Σ_{d ∣ k} φ(d) T(d, k/d) + R(k)` and
`6k · N_polar(k) = Σ_{d ∣ k} φ(d) T(d, k/d)`, with
`T(d, D) = 2^D + 2(−1)^D + [2 ∣ d] 3·2^D + [3 ∣ d] 2(2^D − (−1)^D)` (a
permutation of the positions enters through the parity and the
divisibility by 3 of the order `d` of the rotation) and `R(k) = 3k·2^(k/2)`
for even `k`, `2k (2^L − (−1)^L)` for `k = 2L + 1`; their difference
(`cpPoly_polarPoly`) counts the polytypes equal to their reverse. The
matrix statement of the twisted trace is not
needed for `≠` and stays with phase 3.

### Phase 3: composition with adjacency

Weights on rows (ADR-0018 phase 3) times transfer matrices: the entries of
`T_g` become `Σ` of weights, and the generating polynomial by composition
of constrained stacks follows as in `Framework/Kinds.lean`. Instance: a
heterostack with a bonding rule (a Janus layer that bonds only through its
Se face, or no two identical layers in the same registry).

**Implemented (phase 3, geometric case).** Decided with the user: first
the case where the constraint is geometric (on the stack, for instance the
lateral positions) and the kinds decorate the layers freely; a rule that
depends on the kinds waits for the choice of the physical rule.
Heterostacks are the product of the constrained stacks and the kind words
on the layers (`HeteroChain`), and Burnside with weights factorises
(`Framework/AdjacencyKinds.lean`, **`hetero_poly`**):
`|G| · N = Σ_g |Fix(g)| · ∏_{cycles O of g on the layers} p_{|O|}`,
`p_j = Σ_i X_i^j`, the coefficient of `∏ X_i^{s_i}` counting the
heterostacks of that composition (`coeff_heteroGen`). Open stacks
(`hetero_adj_poly`): `p₁ⁿ` or `p₁^(n mod 2) p₂^⌊n/2⌋`; periodic
(`hetero_periodic_poly`): `p_d^(k/d)` for a rotation of order `d`,
`p₁^f p₂^((k−f)/2)` for a reflection with `f` fixed positions
(`card_refl_fixed`: `1` for odd `k`, `2` or `0` for even `k`).
`Instances/ClosePacked/Hetero.lean`: close packing with any number of
kinds, **`cpHetero_open`**
(`4N = 2ⁿ p₁^(n+1) + 0ⁿ p₁^(n+1) + 2^(⌊n/2⌋+1) p₁^((n+1) mod 2) p₂^⌊(n+1)/2⌋`),
**`cpPolyHetero_closed`** (`12k · N = Σ_{d ∣ k} φ(d) T(d, k/d) p_d^(k/d) + R(k)`,
`R(k) = 2k (2^L − (−1)^L) p₁ p₂^L` for `k = 2L + 1`,
`L ((4·2^L + 2(−1)^L) p₁² p₂^(L−1) + (2·2^L − 2(−1)^L) p₂^L)` for `k = 2L`)
and **`polarPolyHetero_closed`** (`6k · N = Σ_{d ∣ k} φ(d) T(d, k/d) p_d^(k/d)`),
checked against brute force with two kinds (open `n ≤ 7`, periodic
`k ≤ 8`). Pending: weighted transfer matrices for a rule that depends on
the kinds, with the JAM rule.

## Consequences

### Positive
- The classical polytype counts (close packings, McLarnan's table) become
  theorems of Strata, the direct comparison the article needs.
- Physical stacking rules are expressible, with the same Burnside
  machinery and the same `G` acting on sites, atoms and layers.
- The closure condition of the Hägg alphabet stops being a gap: periodic
  stacks are counted in the alphabet where the constraint is local.

### Negative
- Fixed points are no longer determined by a profile of a few numbers:
  each `g` brings a matrix (`Fix(g)` × `Fix(g)`), so kernel evaluation
  grows with the square of the number of fixed rows; the list technique of
  ADR-0018 (`orbitFix_eq_list`) will be needed from the start.
- Closed forms for every `n` need the eigenvalues or a recurrence of each
  `T_g`; for small matrices (close packing) they are explicit, in general
  only the recurrence is.

### Neutral
- Free stacks are the case `A = ⊤` (`T_g` all ones, `1ᵀ T_gⁿ⁻¹ 1 = aⁿ`);
  the existing formulas are not rewritten, a lemma ties them.

## References

- `Strata/Framework/FixedPoints.lean` (`card_fixed_chains`),
  `Strata/Framework/Flip.lean` (`IsFlip`, `card_fixed_flip`),
  `Test/Necklaces.lean`, `Test/StackReflections.lean`.
- T. McLarnan, Z. Kristallogr. 155 (1981) 227–245, 247–268, 269–291;
  J. E. Iglesias, Z. Kristallogr. 155 (1981); Salzmann et al., Acta
  Cryst. A82 (2026).
- Related: [ADR-0018](0018-polya-de-bruijn-bridge.md),
  [ADR-0017](0017-scaffold-group-restriction-slots.md).
