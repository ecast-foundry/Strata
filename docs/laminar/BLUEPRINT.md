# Laminar blueprint: building Laminar on Strata

Laminar (Rust) enumerates, canonicalises and counts layered stackings.
Strata (Lean 4) is its certified reference: every concept Laminar
implements has a definition here, and every number Laminar computes has a
theorem here. This file says what Laminar should contain, in what order,
and where each piece comes from.

**Read first:** [`docs/NOTATION.md`](../NOTATION.md). Laminar uses the same
words as Strata. Lean's camelCase becomes snake_case in Rust: `siteAct` is
`site_act`, `RowSystem` stays `RowSystem`. The rule that matters most is
the split between the two levels:

- the **physical** level: site, species, layer, stack, material;
- the **written** level: column, token, row, chain, canonical form.

A Rust type of written objects is a `Row` or a `Chain`, never a `Layer` or
a `Stack`. A function that returns chains is `…_chains`.

## 1. The core, mirroring the framework

Laminar's core is generic over a spec, as Strata's framework is. JAM,
close packing, the square, rectangular and PbO-type cells are instances,
not the core.

| Rust (target) | Strata | what it is |
|---|---|---|
| `trait Spec { type Token; type G; fn r(); fn site_act(g); fn token_act(g); fn layer_act(g, n) }` | `ColumnarSpec` (`Framework/Spec.lean`) | alphabet, `r` sites, one group `G`, three actions |
| `ProductSpec` | `ProductSpec` (`Framework/ProductSpec.lean`) | `G = P × K`: `P` moves only the sites, `K` the layers and tokens |
| `FlipSpec` | `FlipSpec` (`Framework/Flip.lean`) | `K = ℤ/2`, `v` reverses the stack and applies `σ` to the tokens |
| `Row<S>` | `S.Row` | `r` tokens |
| `RowSystem<S>`, `RowSystem::generated(base)` | `RowSystem`, `RowSystem.generated` | the valid rows, closed under `G` |
| `Chain<S>` | `S.Chain n` | `n` rows; `c[i][j]` is the token of layer `i` at site `j` |
| `chains(n)` | `R.chains n` | chains whose rows are valid |

**The action** (`ColumnarSpec.smul_apply`) is a left action:

```text
(g · c)[i][j] = token_act(g)( c[ layer_act(g, n)⁻¹(i) ][ site_act(g)⁻¹(j) ] )
```

The inverses matter for single elements. Laminar's current
`Perm3(p)` sends `row'[i] = row[p[i]]`, which is the action of `p⁻¹`.
Conjugacy classes and subgroups do not notice this; fixed points of one
given element do.

Several specs over the same alphabet are values, not instances of a
typeclass (ADR-0015, ADR-0016). Laminar should do the same: a spec is data
that can be built at run time from a cell and an option.

## 2. Naming a material: the canonical form

| Rust (target) | Strata | statement |
|---|---|---|
| `kappa(c)` | `κ` (`Framework/Canonical.lean`) | the minimum of the orbit; `κ_eq_iff`: `κ c = κ d` iff `c` and `d` are in the same orbit |
| order on chains | `chainLexLe` (`Core/Order.lean`) | rows compared from the bottom layer up, each row lexicographic over the sites |
| `kappa` for `P × K` | `κ_eq_inf'_κP` (`Framework/Product.lean`) | `κ = min over K of κ_P` (Product Theorem) |
| `kappa_p` for `P = S_r` | `Framework/Columns.lean` | two chains are `P`-equivalent iff their column multisets agree (Column Theorem): sort the columns |
| canonical filter | `filterCanonical_complete`, `filterCanonical_nonredundant` (`Framework/Filter.lean`) | keeping the chains with `κ c = c` gives one chain per material |

The theorems hold for **any** linear order on the tokens. Laminar's
`rank` (`Fixed < Buckled < Empty < Up < Down`) is valid. Canonical chains
from Laminar and from Strata coincide only if the token orders coincide;
the properties are what must agree:
- `kappa` equals the brute-force minimum over all of `G`;
- `kappa` is constant on orbits.

## 3. Counting without generating

| Rust (target) | Strata | statement |
|---|---|---|
| `fixed_count(g, n)` | `burnside_cycles` (`Framework/FixedPoints.lean`) | `\|Fix(g)\|` is a product over the cycles of `layer_act(g, n)` of counts of rows |
| `profile(g)` | `profile`, `fixOfProfile` (`Framework/Flip.lean`) | for flip specs: `(flips?, a_g, b_g)` with `a_g`, `b_g` the rows fixed by `g`, `g²` |
| `fixed_count` for flip specs | `card_fixed_flip` | `a_g^n` if `g` keeps the layers, `b_g^⌊n/2⌋ · a_g^(n mod 2)` if it flips them |
| `burnside_sum(n)` | `burnside_profile` | `\|G\| · N(n) = Σ_g fixed_count(g, n)` |
| `achiral`, `chiral_pairs` | `card_mul_numAchiral` (`Alphabets/Chirality.lean`); from the profile: `achiral_of_profile` (`Alphabets/FlipChirality.lean`) | the chiral/achiral split, Burnside twisted by a sign |
| `orbit_type` | `mark_eq_sum_orbits` (`Alphabets/OrbitTypes.lean`), `marks_system` (`Instances/JAM/OrbitTypes.lean`) | how many materials have each conjugacy class of stabilizer |

Counting needs only the rows: the profile is computed once per element of
`G`, and then every `n` is a closed form. `N(n) · |G|` overflows `u64`
before `N(n)` does; accumulate in `u128`.

## 4. Constraints between adjacent layers

| Rust (target) | Strata | statement |
|---|---|---|
| `chains_adj(n, rule)` | `RowSystem.chainsAdj` (`Framework/Adjacency.lean`) | chains whose consecutive rows satisfy a rule `A`, invariant under `G` |
| transfer matrix | `card_chained`, `sum_chained` (`Framework/Walks.lean`) | fixed chains are walks in the graph of the rule |
| `burnside_adj` | `burnside_adj` | Burnside for constrained chains |
| rule "adjacent rows differ" | `chainsNe`, `neTerm`, `burnside_ne` | closed form for the fixed points |
| close packing | `cpChains`, `cp_count`, `cp_values` (`Instances/ClosePacked/Stacks.lean`) | `4 N(n + 1) = 2ⁿ + 0ⁿ + 2^(⌊n/2⌋ + 1)` |

## 5. Periodic chains

| Rust (target) | Strata | statement |
|---|---|---|
| `PeriodicChain<S>` | `PeriodicChain` (`Framework/AdjacencyPeriodic.lean`) | maps `ℤ/k → rows`; `Γ` moves the positions through `ρ : Γ → D_k` |
| `periodic_chains(k, rule)` | `chainsP` | periodic chains satisfying an adjacency rule |
| fixed points of rotations, reflections | `Framework/PeriodicWalks.lean`, `burnside_periodic_ne` | rotations as twisted blocks; reflections cut open |
| polytypes | `cpPoly_closed`, `polarPoly_closed`, `cpPoly_values`, `polarPoly_values` (`Instances/ClosePacked/Polytypes.lean`) | McLarnan's tables (Barlow, ZnS) for `k ≤ 14` and closed forms for every `k` |
| periodic options without a rule | `Test/Necklaces.lean`, `Test/StackOptions.lean` | necklaces, bracelets, Hägg type |

"Period" is the word for the repeat unit of a periodic chain; "cell" is the
lateral cell (hexagonal, square, PbO-type). The combinatorial cells of
*Stacking as Words* (S₃-palindromic × periodic, a classification of
words) are **word classes**: `WordClass` (`PP`, `Pp`, `pP`, `Ap`).

## 6. Several kinds of layer

| Rust (target) | Strata | statement |
|---|---|---|
| `Kind`, kind word | `ι`, `kind` (`Framework/Kinds.lean`) | each layer has a kind; the symmetries never change it |
| `HeteroChain<S>` | `HeteroChain` (`Framework/AdjacencyKinds.lean`) | a chain and a kind word on its layers |
| composition polynomial `N_n(X)` | `heteroGen`, `hetero_poly` | `\|G\| · N_n = Σ_g \|Fix(g)\| · ∏_{cycles O of g} p_{\|O\|}`, with `p_j = Σ_i X_i^j` |
| kinds on flip specs | `card_mul_kGen` (`Framework/Kinds.lean`), `card_mul_twoGen` (`Framework/TwoKinds.lean`) | composition by profiles |
| on a substrate | `card_mul_subGen` (`Framework/KindsSubstrate.lean`) | pairs (substrate row, chain) |
| instances | `heteroPoly` (JAM 1H/Janus), `tmd4Poly` (TMDs), `Instances/PbO/Heterostacks.lean`, `cpHetero_open`, `cpPolyHetero_closed`, `polarPolyHetero_closed` | closed forms for every `n` and `k` |

## 7. The instances

| cell | Strata | group | spec |
|---|---|---|---|
| hexagonal (JAM) | `Instances/JAM/` | `S₃ × ℤ/2`, order 12 | `jamSpec`, rows `plRows`, `bplRows`, `buRows`, `bbuRows`, `opt5Rows`…`opt8Rows` |
| close packing | `Instances/ClosePacked/` | `S₃ × ℤ/2` on positions A/B/C | `cpSpec`, `positions` |
| square | `Instances/Square/` | `D₄ × ℤ/2`, order 16 | `sqSpec` |
| rectangular | `Instances/Rectangle/` | `D₂ × ℤ/2`, order 8 | `rectSpec` |
| PbO/FeSe type | `Instances/PbO/` | order 64, not a product | `pboSpec`, `vSpec` |

PbO is the case that needs the general `Spec`: its `n`-glide turns a layer
over and moves the sites at once (ADR-0016).

## 8. Stages

Each stage ends with tests against Strata's values. Reference data, all of
it generated from Strata definitions and self-checked, comes from the
export script kept with the maintainer's notes (`notes/laminar/`, outside
the repository): `strata-jam.json` today, extended stage by stage.

1. **Vocabulary.** Rename to `NOTATION.md`:
   - `JamChain → Chain<JamSpec>` and `JamOption →` an instance selector;
   - `Cell` (the combinatorial cells of *Stacking as Words*) becomes
     `WordClass`, so that "cell" stays the lateral cell;
   - `Stabilizer`, which classifies by size, becomes a conjugacy class
     `U1…U10`;
   - `is_buckled`, which is wrong for Janus 1H and unused, is removed.
2. **Generic core + JAM.**
   - Build `Spec`, `RowSystem`, `Chain`, `kappa`, `children` and
     `augment_to` over the generic spec, with JAM as the first instance.
   - Test against Strata:
     - `q`;
     - the number of materials for `n ≤ 5`, against `card_orbits_PL`… and
       `card_orbits_opt5`…;
     - `fixed_count` by element class (`card_fixed_PL`…, `card_fixed_flip`);
     - orbit types (`marks_system`);
     - achiral counts (`achiral_PL`…).
3. **Counting by profiles.** `profile` and `burnside_sum` for every `n` in
   `u128`. Test against the closed forms, `n` up to 16.
4. **Other cells.** Square, rectangular and PbO instances. Test:
   - square: `orbits_adjP`, `orbits_diagB`, …;
   - rectangular: `orbits_rectP`, `orbits_rectB`;
   - PbO: `orbits_fese`, `orbits_fete`, `orbits_janus`, `orbits_polar`;
   - achiral counts: `achiral_adjP`…, `achiral_rectP`, `achiral_rectB`,
     `achiral_fese`, `achiral_janus`, `achiral_polar`, `achiral_antipolar`.
5. **Adjacency.**
   - Implement `chains_adj` and transfer matrices.
   - Close packing: test against `cp_values`.
6. **Periodic chains.**
   - Implement `PeriodicChain` and `D_k`.
   - Polytypes: test against `cpPoly_values`, `polarPoly_values` and the
     closed forms.
7. **Kinds.**
   - Implement `HeteroChain` and the composition polynomial.
   - Test against `heteroPoly_two`, `heteroPoly_three`, `tmd4Poly_two`,
     the PbO heterostacks and the close-packed heterostacks.

## 9. For Laminar's assistant

A line for Laminar's `CLAUDE.md` (the maintainer adds it):

```text
Strata (~/Labs/Strata) is the certified reference. Before naming or
implementing anything, read docs/NOTATION.md and docs/laminar/BLUEPRINT.md
there; use Strata's vocabulary (snake_case of the Lean names), and take
reference values from the export script described in the blueprint.
Never change Strata from Laminar sessions.
```

When Strata and Laminar disagree on a number, Strata's theorem is the
reference; on a name, `NOTATION.md` is. A disagreement found in Strata
itself is reported to the maintainer, not patched from Laminar.
