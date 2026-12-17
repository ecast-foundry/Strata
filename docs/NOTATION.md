# Notation and terminology

One vocabulary for the article, Strata (Lean), canonJAM (Python) and
Laminar (Rust). Each concept has one word, and the same word appears in
every language. Lean uses camelCase, Python and Rust use snake_case; the
words do not change. The article writes the mathematics with symbols, the
code writes them with identifiers, and this file pairs them.

**Status:** adopted (2026-12-03). Strata follows it; the rename table at
the end (§10) records what changed. canonJAM and Laminar keep their current
names until they are aligned; their columns give the current name and the
target one.

## 1. The two levels

Every name lives on one of two levels:

| level | what it is | words |
|---|---|---|
| **physical** (formalism) | the material: what the symmetries act on | site, species, layer, stack, material |
| **written** (syntax) | the symbols that describe it | column, token, row, chain, canonical form |

| physical | written | relation |
|---|---|---|
| site (`sitio`) | column (`columna`) | a site, followed through the chain, is a column |
| species (`especie`, "atom") | token (`token`) | a token is a symbol of the alphabet `A`; it may encode one or more species (`+x`, `(+x−y)`) |
| layer (`capa`) | row (`fila`) | a row is a layer written: `w : [r] → A` |
| stack (`pila`) | chain (`cadena`) | a chain is a stack written: `n` rows |
| material (`material`) | orbit, canonical form (`órbita`, `forma canónica`) | a material is an orbit of chains; `κ` names it |

Rules:

1. **A name says its level.** A definition that returns chains is called
   `…Chains`, never `…Stacks`. A type of written objects is called
   `…Chain`/`…Row`. "Layer" and "stack" appear only in names of physical
   things: the layer group, the action on layers (`layerAct`), a count of
   stacks in a docstring.
2. **"Atom" means a chemical species**, as in JAM's `Token Atom` (the
   tokens of JAM are built from atoms). The symbols of an alphabet are
   **tokens**, and the group acts on them through `tokenAct`.
3. **"Cell" means the lateral cell** (hexagonal, square, rectangular,
   PbO-type). The repeat unit of a periodic chain is its **period**.
   The four combinatorial cells of *Stacking as Words* (S₃-palindromic or
   not × periodic or not) are a classification of words, not a cell: they
   are **word classes** (`WordClass`, §4).

## 2. One letter per meaning

| symbol | meaning | never also |
|---|---|---|
| `r` | number of sites (columns) of a layer | |
| `A` | alphabet (tokens) | |
| `R` | row system: the valid rows, closed under `G` | |
| `q` | `\|R\|` | |
| `n` | number of layers of an open stack | the period |
| `k` | period of a periodic stack (`ℤ/k`, `D_k`) | the number of layers of an open stack |
| `G` | symmetry group | |
| `P`, `K` | site group and layer group, when `G = P × K` | the counting polynomial (use `N`) |
| `v` | the flip of the stack (generator of `ℤ/2`) | |
| `ε` | `G → ℤ/2`: which elements flip the stack | |
| `σ` | vertical reflection of the tokens (`FlipSpec`) | |
| `H` | a subgroup `H ≤ G` | the group of a periodic option (use `Γ`) |
| `Γ`, `ρ` | group of a periodic option and its action `ρ : Γ → D_k` on the period | |
| `χ` | `Γ → ℤ/2`: whether an element swaps the two choices of a periodic option | the canonical form |
| `κ` | the canonical form: the minimum of the orbit | anything else |
| `N(n)`, `N(k)` | number of materials (orbits) | |
| `N_n(X)` | the same, counted by composition (`X_i` marks a layer of kind `i`) | |
| `p_j` | power sum `Σ_i X_i^j` | |
| `ι` | the kinds of layer | |

## 3. Cell, tokens, rows

| concept | article | español | English | Strata (Lean) | canonJAM (Python) | Laminar (Rust) now → target |
|---|---|---|---|---|---|---|
| spec: alphabet, sites, group and its three actions | `(A, r, G, s, a, λ)` | spec | spec | `ColumnarSpec` | — | — → trait `Spec` |
| spec with `G = P × K` | | spec producto | product spec | `ProductSpec` | — | — → `ProductSpec` |
| spec whose layer group is `ℤ/2` | | spec con volteo | flip spec | `FlipSpec` | — | — → `FlipSpec` |
| number of sites | `r` | número de sitios | number of sites | `S.r` | — | — |
| alphabet | `A` | alfabeto | alphabet | `S.A` | `base_tokens_for_option` | — → `S::Token` |
| token | `a ∈ A` | token | token | `S.A`, JAM `Token Atom` | token | `Token` |
| row (a layer written) | `w : [r] → A` | fila | row | `S.Row` | row | `[Token; 3]` → `Row<S>` |
| row system (valid rows) | `R` | sistema de filas | row system | `RowSystem S`, `RowSystem.generated`, `rowsOf b` (one base row) | `rows_for_option` | `all_rows` → `RowSystem<S>` |
| JAM option | `o` | opción | option | `OptionType`, `plRows`…`opt8Rows` | option `1..8` | `JamOption` |

## 4. Chains and stacks

| concept | article | español | English | Strata (Lean) | canonJAM | Laminar now → target |
|---|---|---|---|---|---|---|
| chain (a stack written) | `c ∈ A^{n×r}` | cadena | chain | `S.Chain n` | chain (`array_to_chain`) | `JamChain` → `Chain<S>` |
| valid chains | `X_n = R^n` | cadenas válidas | valid chains | `R.chains n` | `all_chains` | `augment_to` (orbits only) → `chains` |
| column (a site written) | `c_{·j}` | columna | column | `Chain.column` | `sort_cols` | — |
| chains with adjacency rule | `X_n^A` | cadenas con regla de adyacencia | constrained chains | `R.chainsAdj`, `chainsNe` | — | — → `chains_adj` |
| periodic chain | `ℤ/k → R` | cadena periódica | periodic chain | `PeriodicChain` | — | — → `PeriodicChain<S>` |
| minimal period of a word | | periodo mínimo | period | `minimalPeriod`, `period` (Test) | — | `period_word`, `period` |
| word class (the combinatorial cells of *Stacking as Words*: S₃-palindromic × periodic) | | clase de palabra | word class | — | — | `Cell` → `WordClass` (`PP`, `Pp`, `pP`, `Ap`) |

### Writing a chain as text

A chain has two text forms. Both separate their blocks with `/`, so a
reader must be told which one it gets (Laminar: `--syntax rows|columns`).

| syntax | blocks | inside a block | MoS₂ 1H bilayer | where |
|---|---|---|---|---|
| **rows** | one per layer, layer `0` first | the tokens of the row, site `0` first | `+0*j(+k-k)/*j+0(+k-k)` | Laminar (default) |
| **columns** | one per site, site `0` first | the tokens of the column, layer `0` first | `+0*j/*j+0/(+k-k)(+k-k)` | canonJAM (`array_to_chain`, `chain_to_array`), JAM |

Layer `0` is the first index of `Chain.row` and `Chain.column`; Strata
has no geometry, and Laminar places layer `0` at the bottom of the
exported structure. Tokens are written as in JAM: `+0`, `+x`, `-x`, `*x`,
`(+x-y)`.

The displacement cell of the PbO type adds one more token. An atom in the
plane displaced along an in-plane direction is written `*x@d`, with
`d ∈ {+x, +y, -x, -y}`. These are the slots `Disp.lat 0, 1, 2, 3` of
`Instances/PbO/Displacements.lean`. Examples: `*Fe@+x` is Fe displaced
along `+x`, and the antipolar layer is `*Fe@+x+Se*Fe@-x-Se`. The vertical
reflection fixes such a token, and the in-plane part of a symmetry turns
`d` as `D₄` turns the corners of the square (`d4Perm`).

## 5. The group and its actions

| concept | article | español | English | Strata (Lean) | canonJAM | Laminar now → target |
|---|---|---|---|---|---|---|
| symmetry group | `G` | grupo de simetría | symmetry group | `S.G` | `elements_S`, `generate_group` | `Group`, `GroupElement` → `S::G` |
| action on sites | `s` | acción en sitios | site action | `siteAct` | `rot`, `transp` | `Perm3` → `site_act` |
| action on tokens | `a` | acción en tokens | token action | `tokenAct` | `sign` | `v_is_planar` → `token_act` |
| action on layers | `λ_n` | acción en capas | layer action | `layerAct n` | `flip` | → `layer_act` |
| flip of the stack | `v` | volteo | flip | `Z2.v`, `flipLayers` | `flip`, `v_of` | → `flip` |
| which elements flip | `ε` | | flip sign | `IsFlip ε` | `v_of` | → `eps` |
| element classes of `S₃ × ℤ/2` | `e, v, τ, τv, ω, ωv` | clases | element classes | `Burnside/ElementClasses.lean` | `element_index` | — → `e, v, tau, tau_v, omega, omega_v` |

## 6. Orbits, materials, canonical form

| concept | article | español | English | Strata (Lean) | canonJAM | Laminar now → target |
|---|---|---|---|---|---|---|
| material = orbit | `G·c`, `X_n/G` | material, órbita | material, orbit | `orbitRel` | `orbit_representatives` | `augment_to` (one per orbit) |
| canonical form | `κ(c)` | forma canónica | canonical form | `κ`, `κP`, `κList` | `canonical_key`, `kappa_fast` | `kappa_literal`, `kappa_fast` → `kappa` |
| stabilizer | `Stab(c)` | estabilizador | stabilizer | `stabilizer` | `exact_stabilizer` | `Stabilizer` (by size) → `stabilizer` |
| orbit type (conjugacy class of the stabilizer) | `U_1…U_10` | tipo de órbita | orbit type | `Instances/JAM/OrbitTypes.lean` | `stabilizer_conjclass` | → `OrbitType` |
| achiral / chiral pair | | aquiral / par quiral | achiral / chiral pair | `achiral_*`, `numChiral` | — | → `achiral`, `chiral_pairs` |
| proper symmetries | `G⁺ = ker ε` | simetrías propias | proper symmetries | `ColumnarSpec.properSub ε` | — | — |

**Chirality is of the stacking.** An element is **improper** when it flips
the stack (`ε g ≠ 1`); the proper symmetries are `G⁺ = ker ε`, of index 2
(in JAM, `S₃ × {e}`). A material is achiral when its stabilizer contains
an improper element; a chiral material is one `G`-orbit that splits into
two `G⁺`-orbits, an enantiomeric pair. A vertical mirror (its plane
contains the stacking axis, as for a transposition of `S₃`) keeps the
layer order and is **proper** here, unlike in crystallography, where
every mirror is improper. The counts
`achiral`, `chiral_pairs` of `strata-jam.json` follow this convention.

## 7. Counting

| concept | article | español | English | Strata (Lean) | canonJAM | Laminar now → target |
|---|---|---|---|---|---|---|
| fixed chains of `g` | `Fix(g)` | cadenas fijas | fixed chains | `fixRows` (rows), `card_fixed_*` (chains) | `fixed_count`, `v_fixed` | → `fixed_count` |
| profile of `g` | `(ε g, a_g, b_g)` | perfil | profile | `profile`, `fixOfProfile` | — | → `profile` |
| Burnside sum | `Σ_g \|Fix(g)\|` | suma de Burnside | Burnside sum | `burnside_*` | `burnside_sum` | → `burnside_sum` |
| closed form | `N(n)` | forma cerrada | closed form | `closedForm*`, `card_orbits_*` | `closed_form`, `closed_PL` | → `closed_form` |
| mark | `β_X(H)` | marca | mark | `mark`, `marks_*` | `beta_X_for_coset` | — |
| table of marks | `M` | tabla de marcas | table of marks | `marksTable` | `table_of_marks` | — |

## 8. Kinds of layer

| concept | article | español | English | Strata (Lean) | canonJAM | Laminar now → target |
|---|---|---|---|---|---|---|
| kind of layer | `i ∈ ι` | tipo de capa | kind | `ι`, `kind` | — | — → `Kind` |
| heterostack, written | chain + kind word | heterocadena | hetero chain | `HeteroChain` | — | — → `HeteroChain<S>` |
| count by composition | `N_n(X)` | polinomio por composición | composition polynomial | `heteroGen` | — | — |
| power sum | `p_j = Σ_i X_i^j` | suma de potencias | power sum | `pKind` | — | — |

## 9. Adjacency and periodic stacks

| concept | article | español | English | Strata (Lean) | canonJAM | Laminar now → target |
|---|---|---|---|---|---|---|
| adjacency rule | `A(x, y)` | regla de adyacencia | adjacency rule | `A`, `IsAdjInvariant` | — | — |
| transfer walks | `walks` | caminos | walks | `Framework/Walks.lean` | — | — |
| close-packed positions | `A, B, C` | posiciones compactas | close-packed positions | `positions`, `CPos` | — | — |
| polytype (periodic close-packed stack) | `N(k)` | politipo | polytype | `cpPoly`, `polarPoly`, `genPoly` | — | — |
| group of a periodic option | `Γ`, `ρ`, `χ` | | | Test `stackSpec n Γ ρ χ` | — | — |

## 10. Rename table (Strata, applied 2026-12-03)

Grouped by theme; each group is one commit with a full build. Derived
names follow their base (`card_feseLayer → card_feseLayerGroup`,
`chainsEquivLayered → chainsEquivRowChain`, `cpStacks_* → cpChains_*`).

### 10.1 Actions

| now | new | why |
|---|---|---|
| `ColumnarSpec.atomAct`, `ProductSpec.atomAct`, JAM `atomAct` | `tokenAct` | it acts on the tokens of `A`; "atom" is the species |
| `ProductSpec.colAct`, `FlipSpec.colAct` | `siteAct` | the same action as `ColumnarSpec.siteAct` |
| JAM `layerFlip` | `flipLayers` | duplicate of `Framework.flipLayers` |
| docstrings "column group", "the atoms" | "site group", "the tokens" | |

### 10.2 Physical vs written

| now | new | why |
|---|---|---|
| `cpStacks` | `cpChains` | it returns chains |
| `SubStack` | `SubChain` | pairs (substrate row, chain) |
| `Hetero` | `HeteroChain` | a chain and a kind word |
| `Periodic` | `PeriodicChain` | `ℤ/k → Y` is a chain |
| `Layered` | `RowChain` | a chain whose rows live in a `G`-set `Y` |
| `feseLayer`, `janusLayer` (subgroups) | `feseLayerGroup`, `janusLayerGroup` | they are layer groups, not layers |

### 10.3 Letters

| now | new | where |
|---|---|---|
| `k` = number of layers | `n` | `Framework/` and `Core/` signatures and docstrings |
| `H` = group of a periodic option | `Γ` | `Test/Stack*.lean`, `Instances/ClosePacked/Polytypes.lean` (`ρ₀ : H →* D_k`) |
| `κ` = swap of choices | `χ` | `Test/StackOptions.lean` and friends |
| `P` = counting polynomial | `N` | README, ADRs, docstrings of `AdjacencyKinds`, `Hetero`, `Kinds`, `TwoKinds` |

Exception: the periodic files of `Test/` (`Necklaces`, `NecklaceForms`,
`NecklacePrimitive`, `Stack*`) write the period as `n + 1`, so that
`ZMod (n + 1)` is `Fin (n + 1)` by definition. There `n` is the period
minus one, not a number of layers. In `Framework/` and `Instances/` the
period is `k`.

### 10.4 Name families

| now | new | rule |
|---|---|---|
| `squareSpec` | `sqSpec` | instance prefixes: `jam`, `cp`, `pbo`, `sq`, `rect` |
| PbO `sqSpec` (square cell over the height alphabet) | `vSqSpec` | frees `sqSpec`; parallel to `vSpec` |
| `tprofile`, `kprofile` (+ `…L`) | `profileTwoKinds`, `profileKinds` | framework profiles: `profile` + what it profiles |
| `cpHeteroGen` | `cpHetero` | the heterostack version of `X` is `XHetero` |
| `genHetero` | `genPolyHetero` | of `genPoly` |
| `cpHetero_closed`, `polarHetero_closed` | `cpPolyHetero_closed`, `polarPolyHetero_closed` | of `cpPoly`, `polarPoly` |

Not renamed: `Chain`, `Row`, `RowSystem`, `chains`, `chainsAdj`, `chainsNe`,
`chainsP`, `layerAct`, `siteAct`, `K`, `P` (site group), `κ` (canonical
form), the `profile…`/`profile_…` instance pairs (data/lemma), and every
theorem name not listed here.
