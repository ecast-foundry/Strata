# Strata: columnar G-sets in Lean 4

Strata is the foundational repository for the theory of **columnar
G-sets**, a framework introduced here and not yet described elsewhere. The
theory is being developed and machine-checked in Lean 4 + Mathlib first;
the formalization leads naturally to an article, in preparation, that will
present it.

## What is a columnar G-set?

Picture a stack of `n` layers, each layer a row of `r` sites, and each site
holding a token from an alphabet `A`. A **chain** is such an `n × r` array.
Two chains describe the same object when a symmetry carries one to the
other. The symmetries form one finite group `G` with three actions:

- on the **layers** (for example, turning the stack upside down);
- on the **sites**, that is, on the columns (the point symmetry of the
  unit cell);
- on the **tokens** (a sign flip for buckled layers; a rotation of in-plane
  displacements).

Only some rows are allowed (the **valid rows**, closed under `G`), and the
valid chains form a `G`-set. The product case `G = P × K` (a site group and
a layer group that do not interact) covers JAM and the square and
rectangular cells; the general case is needed as soon as one operation
moves sites and transforms atoms at once (PbO/FeSe-type layers). The
questions are the classical ones, asked for this layered shape: how to pick
one canonical chain per orbit, how many orbits there are for each `n`, when
two choices of rows give isomorphic `G`-sets, and why they have equal
counts when they do not.

Strata answers them in general (canonical forms, Burnside enumeration with
closed forms for every `n`, tables of marks and isomorphism criteria) and
works them out for the JAM case study (`G = S₃ × ℤ/2`, three sites, eight
options), for square and rectangular cells, for the PbO/FeSe-type scaffold
(order 64) and for periodic stacks (polytypes).

**Vocabulary.** [`docs/NOTATION.md`](docs/NOTATION.md) fixes the words and
symbols shared by the article, Strata, canonJAM and Laminar: a physical
level (site, layer, stack, material) and a written one (column, token, row,
chain). [`docs/laminar/BLUEPRINT.md`](docs/laminar/BLUEPRINT.md) says how to
build Laminar (Rust) on Strata.

---

## 1. Status

**No `sorry` and no `native_decide`; the main results use only the standard axioms.**

```
$ lake build Strata
Build completed successfully.
```

- The Closed-Form Theorem (orbit counts of JAM) is proved for every `n ≥ 2`
  and all 8 options.
- The general framework `ColumnarSpec` takes one symmetry group `G` acting
  on the sites, the atoms and the layers (ADR-0016); `ProductSpec`, with
  `G = P × K` and an arbitrary site group `P`, is the case of JAM
  (`P = S_r`) and of the square and rectangular cells.
- The 6 conjugacy classes of **elements** and the 10 conjugacy classes of
  **subgroups** of `G` are formalized (ADR-0009, ADR-0014), together with the
  10×10 table of marks.
- `Strata/Audit/Axioms.lean` makes the build fail if any audited result
  depends on more than `propext`, `Classical.choice` and `Quot.sound`.

The Closed-Form Theorem is proved in `Instances/JAM/Enumeration.lean`
(`card_orbits_PL/BPL/BU/BBU`) and `Instances/JAM/Extended.lean` via Burnside's
lemma and the cycle-based fixed-point count of the general framework. The
finite profile of each option (12 elements of `G`, independent of `n`) is
computed on the group (`orbitFix`) and checked by the kernel
(`decide +kernel`). The numerical values for `n = 2..8` are corollaries.

---

## 2. Named results

Results are referred to by name throughout the sources:

| Name | Statement |
|---|---|
| Canonical Form Theorem | `κ`, the minimum of the orbit, is the unique canonical representative |
| Column Theorem | for `P = S_r`, two chains are equivalent iff their column multisets agree up to `K` |
| Product Theorem | for `P × K`, `κ` is the minimum over `K` of `κ_P` |
| Closed-Form Theorem | closed forms for the number of JAM orbits, for every `n ≥ 2` |
| BPL/BU Dichotomy | BPL ≅ BU as `G`-sets iff `n` is even |
| Marks Lemma | two finite `G`-sets are isomorphic iff they have the same marks |
| Subgroup Classification | every subgroup of `G` is conjugate to exactly one of `U₁, …, U₁₀` |
| Fixed-Point Table | `\|Fix(g)\|` for each element class of `G` and each option |
| Chiral Split Theorem | the chiral/achiral split, as Burnside's lemma twisted by a sign |
| Theorems A–D | theory of alphabets: slot models, row orbits, minimal alphabets, equivalence of encodings |

---

## 3. Layout

```
Strata/
  Framework/
    Flip.lean            layer-flip specs (K = Z/2): Burnside and generic profiles
    Spec.lean            ColumnarSpec: one group G, three actions, valid rows (ADR-0016)
    ProductSpec.lean     ProductSpec: G = P × K, general P (S_r as a case) (ADR-0015)
    Involution.lean      homomorphism Z/2 ->* G from an involution
    Canonical.lean       kappa for any finite action: Canonical Form Theorem, kappaList = kappa
    Product.lean         kappa for P x K = min over K of kappa_P (Product Theorem, any P)
    Bridge.lean          equal multisets <-> permutation (any finite domain)
    ListPermEquiv.lean   bridge List.Perm -> Equiv.Perm (n = 3), generalized by Bridge
    Columns.lean         Column Theorem for any r; full multiset <-> P = S_r
    Filter.lean          canonical filter: complete, irredundant; count = number of orbits
    Cycles.lean          counting maps c . tau = f . c by the cycles of tau
    FixedPoints.lean     |Fix(g)| by layer cycles; Burnside for any spec
    SubgroupLattice.lean subgroups by generation on a Cayley model (bit masks); marks of G/S
    OrbitCount.lean      orbits along a surjective hom; splitting orbits by an invariant function
    Restrict.lean        restriction of a spec and its rows to a subgroup of G
    AlphabetMap.lean     change of alphabet compatible with the actions: same counts
    Substrate.lean       orbits of Y x X under G = orbits of X under the stabilizer of a point of Y
    Twist.lean           isomorphic up to an automorphism of G: same counts for every n
    Polya.lean           power action on D -> C; de Bruijn and Polya counts; chains as power actions
    PolyaContent.lean    orbits by content: weighted Burnside and de Bruijn, generating polynomial
    TwoKinds.lean        two kinds of layers on any flip spec: |G| N_n from a two-kind profile
    PolyaWeight.lean     Pólya's theorem with weights; content in several kinds (MvPolynomial)
    Kinds.lean           several kinds of layers on any flip spec, by composition
    KindsSubstrate.lean  the same on a substrate: pairs (substrate position, stack)
    Walks.lean           chained sequences = walks in a graph (transfer matrices); closed form for ≠
    HalfWalks.lean       chained maps intertwining the reversal: the lower half of the stack
    Adjacency.lean       constraints between adjacent layers: fixed points as walks, Burnside
    PeriodicWalks.lean   periodic sequences: twisted blocks (rotations), reflections cut open
    AdjacencyPeriodic.lean  periodic stacks (polytypes) with adjacency constraints; ≠ in closed form
    AdjacencyKinds.lean  heterostacks: a geometric constraint and free kinds; Burnside factorises by cycles
  Alphabets/
    Slots.lean           slot model: alphabet = local configurations (Theorem A)
    RowOrbits.lean       valid rows = sets of row orbits; S_r: K-classes of multisets (Theorem B)
    Equivalence.lean     row-level equivalence => chain-level; cyclic marks are invariants (Theorem D)
    Marks.lean           Marks Lemma: finite G-sets are isomorphic iff they have the same marks
    SubgroupMarks.lean   subgroup marks on chains (fixed or flipped layers); general formula from row triples
    FlipMarks.lean       (non-)isomorphism proofs for flip specs; the "iso iff n even" dichotomy
    Minimal.lean         syntactic congruence: minimal description alphabet (Theorem C)
    Chirality.lean       chiral/achiral split (sign-twisted Burnside)
    FlipChirality.lean   the split from the profile for any flip spec: G+ = ker eps
    OrbitTypes.lean      marks decompose by orbits; orbit types; Burnside-ring identity (generic)
    VerticalSlots.lean   vertical buckling with 2L+1 heights (L = 1 is JAM)
  Audit/
    Axioms.lean          axiom guards for every main result (the build fails if one changes)
  Core/
    Chain.lean           Chain A r n (A, r, n free)
    Action.lean          MulAction (P × K) (Chain A r n) (P, K free)
    Order.lean           piLexLe + chainLexLe + LinearOrder (Chain A r n)
  Orbits/
    Columns.lean         Chain.column, Chain.cols (over Fin r)
    Equivalence.lean     OrbitEquiv (P, K free)
  Canonical/
    Computable.lean      kappaComputable by foldr; equal to kappa (kappaComputable_eq_kappa)
  Instances/
    JAM/
      Tokens.lean        Token, OptionType, Token.sign (the JAM alphabet)
      Spec.lean          JAM as a ProductSpec (generated rows)
      Canonical.lean     Canonical Form and Product Theorems for JAM, as corollaries
      Columns.lean       Column Theorem for JAM, as a corollary
      Enumeration.lean   Closed-Form Theorem for every n >= 2, options 1-4, via Burnside + cycles
      Slots.lean         the JAM alphabet is the slot alphabet {+, 0, -}, with 0 excluding +-
      RowOrbits.lean     the 4 binary options as classes of token multisets
      Extended.lean      options 5-8 (1H, 1T, Janus 1H, Janus 1T): rows, q, Closed-Form Theorem
      Dichotomy.lean     BPL/BU Dichotomy: BPL ~ BU iff n even
      NoTwist.lean       BPL/BU: no isomorphism of groups behind their equal counts (the center is {1, v})
      Minimal.lean       minimal alphabets: 7 options are minimal; in option 7 the Janus pairs are interchangeable
      Filter.lean        the filter over all valid chains returns the Closed-Form count
      Chirality.lean     chiral/achiral counts for JAM; sphericity of the 10 subgroup classes
      ChainMarks.lean    marks of the 10 subgroups on X_n, every n, 8 options (4 tables)
      Isomorphisms.lean  option 5 ~ BPL, 6 ~ BU, 7 ~ 8 for every n
      SubgroupClassification.lean  every subgroup ~ exactly one U_i; BBU ~ option 7
      OrbitTypes.lean    orbit-type multiplicities (USCI-CF exponents) for every n, 8 options
      Instances.lean     JAMK = Bool, LinearOrder (Token Unit), allElems
      ValidRows.lean     alphabets PL/BPL/BU/BBU + XPL/XBPL/XBU/XBBU
      ClosedForms.lean   number of configurations for every n; values for n = 2..8
      Heterostacks.lean  two kinds of layers by composition: 1H/Janus 1H and MoS2/WS2, every n
      TMD.lean           MoS2, WS2, MoSe2, WSe2 stacks by composition (four variables), every n
    Square/
      Spec.lean          square cell: D4 on 4 corners; the Column Theorem fails
      Options.lean       illustrative options (adjacent/diagonal, planar/buckled)
      Chirality.lean     achiral counts of the 4 options, every n
      Subgroups.lean     27 subgroup classes of D4 x Z/2 and their table of marks
      NonIso.lean        adjacent-planar and diagonal-buckled: equal counts, never isomorphic
      Twist.lean         ... but isomorphic up to an automorphism of D4 x Z/2 (m_z -> m_z C2)
    Rectangle/
      Spec.lean          rectangular cell: D2 = {1, r2, sr1, sr3} <= D4; the Column Theorem fails
      Options.lean       long edge / short edge / diagonal, planar and buckled; counts for every n
      Chirality.lean     achiral counts of the planar and buckled families, every n
      NonIso.lean        planar: pairwise distinct; buckled: isomorphic iff n even
      Subgroups.lean     16 subgroups of D2 x Z/2 (abelian, 16 classes) and their table of marks
      OrbitTypes.lean    symmetry types of the 6 options and how many stacks of each, every n
      Twist.lean         the equal counts are twists: swap two involutions of D2 (outer automorphism)
    PbO/
      Group.lean         PbO/FeSe-type cell: the scaffold group (order 64) as a fibre product; C2z fixes the sites
      Vertical.lean      vertical slots: same counts as the square cell; FeSe-type and Janus rows
      Stacks.lean        stacks of FeSe-type and Janus layers: closed forms for every n
      Chirality.lean     achiral counts: FeSe-type splits as the square; odd Janus stacks are chiral; polar = antipolar
      Displacements.lean in-plane displacement slots under 4/mmm; C2z moves atoms; the vertical model embeds
      Lateral.lean       polar and antipolar Fe displacements: different orbits, same counts for every n
      LayerGroup.lean    group of one layer (stabilizer): counts with registries distinguished; shift by one layer
      Substrate.lean     registries distinguished = a stack on a substrate; a substrate is not one more layer
      Twist.lean         polar and antipolar: not isomorphic G-sets, isomorphic up to exchanging m_z and inversion
      Heterostacks.lean  FeSe/FeTe and FeSe/Janus FeSeTe stacks by composition, every n; FeTe alone counts as FeSe
      SubstrateStacks.lean  stacks on an FeSe substrate: monolayer (64) and bulk (32, Janus polarity)
    ClosePacked/
      Stacks.lean        close packing A/B/C, no AA, under S3 x Z/2: 4 N_{n+1} = 2^n + 0^n + 2^(n/2+1)
      Polytypes.lean     close-packed polytypes k <= 14: Barlow (D_k x S3) and polar ZnS (Z/k x S3), McLarnan's tables
      Hetero.lean        close-packed heterostacks (several kinds of layers), open and periodic, every n and k
  Burnside/
    ElementClasses.lean  6 conjugacy classes of elements of G = S3 x Z/2
    SubgroupClasses.lean 10 conjugacy classes of subgroups of G (Burnside ring)
    CayleyGZ2.lean       Cayley model of G; subgroup classification by generation
    Marks.lean           Fixed-Point Table for every n (4 options), corollary of card_fixed_jam
    MarksTable.lean      10x10 table of marks
    Enumeration.lean     closed forms = Burnside sums, for every n
Strata.lean              root module
Test/
  BinaryWords.lean       framework test: binary words up to reverse-complement, a known count
  Necklaces.lean         periodic stacks: binary necklaces and bracelets (OEIS A000011, A000013), k <= 8
  NecklaceForms.lean     closed forms of the necklace and bracelet counts for every k
  NecklacePrimitive.lean primitive stacks: N(k) = sum over d | k of primitive counts, Moebius,
                         Salzmann et al.'s Table 1 (OEIS A000046, A000048) for k <= 15
  StackOptions.lean      the other periodic options: rotations only (A000031), turning over
                         (A000029), Hagg type (turning over swaps the choices, A053656); closed forms;
                         Hagg = necklaces with interchangeable choices for odd k
  StackIsomorphisms.lean the four D_k options (F, Hagg, and their alternating versions): for even
                         k a gauge relabelling gives F ~ alternating, Hagg ~ alternating Hagg;
                         F and Hagg are never isomorphic; exactly two G-sets, for every even k
  StackChirality.lean    chiral/achiral split of F and Hagg for every k; for odd k every
                         Hagg-type stack is chiral
  StackTypes.lean        orbit types (minimal period, chirality) of the D_k options for every k,
                         by transport to primitive stacks; Moebius inversion
  StackReflections.lean  Hagg type: achiral stacks have even period and only reflections between
                         layers, for every k
  StackReflectionsF.lean non-polar: the achiral orbits through layers, between layers and mixed,
                         in closed form for every even k
```

The 6 conjugacy classes of **elements** are the input of Burnside's lemma
(the Fixed-Point Table). The 10 conjugacy classes of **subgroups** are the
input of the Burnside ring and the table of marks. Both are formalized
(ADR-0009 and ADR-0014).

---

## 4. `Framework/ListPermEquiv.lean`

A bridge `List.Perm` → `Equiv.Perm` for size 3. Mathlib has no
`List.Perm.equiv`, so it is built here:

```lean
lemma exists_perm_of_list_perm_3 [DecidableEq α] (a b : Fin 3 → α)
    (h : List.Perm [a 0, a 1, a 2] [b 0, b 1, b 2]) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, a (π.symm i) = b i
```

### Strategy: 5 cases by multiplicity

The proof splits on the pattern of equalities in `b`:

1. **Constant** (`b 0 = b 1 = b 2`): `Equiv.Perm.refl`.
2. **Two equal** (`b 0 = b 1 ≠ b 2`): 3 subcases, closed by
   `perm012.symm`, `Equiv.swap 1 2` or `1`.
3. **Two equal** (`b 1 = b 2 ≠ b 0`): 3 subcases, as in case 2.
4. **Two equal** (`b 0 = b 2 ≠ b 1`): 3 subcases, as in case 2.
5. **All distinct**: `Classical.choose` + `Equiv.ofBijective`.

In each case the key step is to **locate the singleton** (the value of `b`
that occurs once) in `a` by counting: `[a].count x = [b].count x`, so the
singleton of `b` occurs once in `a`, and the other two values of `a` are the
duplicate.

### Use and generalization

`exists_perm_of_list_perm_3` closed the first proof of the Column Theorem for
JAM (`jamEquiv_iff_cols`, in the retired legacy layer). The Column Theorem is
now proved for any `r` in `Framework/Bridge.lean`
(`exists_equiv_of_map_univ_eq`), which generalizes this lemma from `Fin 3` to
any finite domain. `ListPermEquiv.lean` is kept as a standalone result that
depends only on Mathlib.

---

## 5. Design decisions

### 5.1. `JAMK = Bool` (instead of `Multiplicative (ZMod 2)`)

`ZMod 2` carries the `Field` instance, which is `noncomputable` and blocks
`decide`. `Bool` with `Bool.xor` is decidable and needs no `Classical`. The
group structure is isomorphic to `ZMod 2`.

### 5.2. Planar vs buckled action

**PL/BPL** are planar (`K` only flips layers); **BU/BBU** are buckled (`K`
flips layers **and** sign-flips tokens):

- **PL/BPL**: `applyG' (fun _ t => t)`: trivial sign.
- **BU/BBU**: `applyG' signFn2`: inline sign flip.

### 5.3. `chainLexLe` as a composition of `piLexLe`

`chainLexLe` is defined by recursion on `n`, with `piLexLe` on each row. It
reuses the four properties of `piLexLe` (`refl`, `antisymm`, `total`,
`trans`) to build `chainLexLe_*` and the instance `LinearOrder (Chain A r n)`.

### 5.4. `kappaComputable` by `foldr`

The computable version of `κ` folds over an explicit list of group elements
(`allElems`, the 12 elements of `JAMP × JAMK`) instead of using
`Finset.min'`, which is `noncomputable`. It is the general `κList` by
definition, so it equals `κ` whenever the list contains the whole group
(`κComputable_eq_κ`; for JAM, `κComputable_allElems_eq_κ`).

### 5.5. No `native_decide` (since 2026-12-01)

Every finite check is a kernel decision (`decide +kernel`); see
`docs/ROADMAP.md` §A. The earlier `native_decide` setup (`chainToNatList`,
a `lean_exe` with `supportInterpreter := true`, module-local `abbrev`s,
`public meta import`) is retired; ADR-0005, ADR-0006 and ADR-0008 record it.

---

## 6. Status by result

| Result | File | Status |
|---|---|---|
| `G ≅ S₃ × ℤ/2`, `\|G\| = 12` | `Instances/JAM/Canonical.lean` (`Gs`), `Instances/JAM/Enumeration.lean` (`card_Gs`) | DONE |
| `~` is an equivalence relation | `Orbits/Equivalence.lean` (`orbitEquiv_equivalence`); `JamEquiv` in `Instances/JAM/Canonical.lean` | DONE |
| Canonical Form Theorem | `Framework/Canonical.lean` (general), `Instances/JAM/Canonical.lean` | DONE, general |
| Column Theorem (`jamEquiv_iff_cols`) | `Framework/Columns.lean` (any `r`), `Instances/JAM/Columns.lean` | DONE, general |
| Product Theorem (structural part) | `Framework/Product.lean` (any `P`), `Instances/JAM/Canonical.lean` | DONE, general |
| Burnside's lemma for any spec | `Framework/FixedPoints.lean` (`burnside_cycles`), `Framework/Flip.lean` | DONE, general |
| Closed-Form Theorem | `Instances/JAM/Enumeration.lean`, `Instances/JAM/Extended.lean` | DONE, every `n ≥ 2`, 8 options |
| Semantic model of PL | `Instances/JAM/Spec.lean` (`plRows`, `card_plRows`) | DONE |
| Fixed-Point Table | `Burnside/Marks.lean` | DONE, 4 options |
| 6 conjugacy classes of elements of `G` | `Burnside/ElementClasses.lean` | DONE |
| 10 conjugacy classes of subgroups of `G` | `Burnside/SubgroupClasses.lean` | DONE |
| 10×10 table of marks | `Burnside/MarksTable.lean` | DONE (kernel, Cayley model) |
| Marks Lemma | `Alphabets/Marks.lean` | DONE, general (any finite group, finite `G`-sets) |
| BPL/BU Dichotomy | `Instances/JAM/Dichotomy.lean` (`bpl_bu_dichotomy`) | DONE: isomorphic iff `n` even |
| Marks of `X_n` (all subgroups, every `n`, 8 options) | `Instances/JAM/ChainMarks.lean` | DONE |
| Option 5 ≅ BPL, 6 ≅ BU, BBU ≅ 7 ≅ 8 as `G`-sets, every `n` | `Instances/JAM/Isomorphisms.lean`, `Instances/JAM/SubgroupClassification.lean` | DONE: the 8 options are 4 configuration spaces |
| Subgroup Classification | `Instances/JAM/SubgroupClassification.lean` | DONE |
| Orbit-type multiplicities (USCI-CF), every `n ≥ 2`, 8 options | `Instances/JAM/OrbitTypes.lean` (`usci_*`) | DONE |
| Square cell (`P = D₄`, vertical buckling): the Column Theorem fails; illustrative options with counts for every `n`; 27 subgroup classes of `D₄ × ℤ/2`, table of marks and Marks Lemma; adjacent-planar ≇ diagonal-buckled for every `n ≥ 1` despite equal counts | `Instances/Square/` | DONE (first instance with `P < S_r`) |
| Rectangular cell (`P = D₂ ≤ D₄`, `\|G\| = 8`): long and short edges separate; within each family the three options have equal counts; planar: never isomorphic; buckled: isomorphic iff `n` even; all six pairs isomorphic up to an outer automorphism of `D₂ × ℤ/2`; 16 subgroups of `D₂ × ℤ/2` (abelian), 16 × 16 table of marks in closed form and Marks Lemma; symmetry types of the 6 options for every `n` | `Instances/Rectangle/`, `Alphabets/FlipMarks.lean` | DONE |
| Chiral Split Theorem | `Alphabets/Chirality.lean`, `Instances/JAM/Chirality.lean` | DONE, general; sphericity of the 10 classes |
| Chiral split from the profile on any flip spec (`G⁺ = ker ε`); achiral counts of the square, rectangular and PbO-type options, every `n` | `Alphabets/FlipChirality.lean`, `Instances/{Square,Rectangle,PbO}/Chirality.lean` | DONE |
| Options 5–8 (extended: 1H, 1T, Janus 1H, Janus 1T) | `Instances/JAM/Extended.lean` | DONE: rows, q, Closed-Form Theorem for every `n ≥ 2` |
| Canonical filter | `Framework/Filter.lean`, `Instances/JAM/Filter.lean` | DONE, general correctness (complete, irredundant, same output with the computable and fast `κ`; count = `\|X/G\|`) |
| Bridge `List.Perm → Equiv.Perm` | `Framework/ListPermEquiv.lean` | DONE |
| Bridge to Pólya–de Bruijn: chains as power actions (cells and rows views), de Bruijn's fixed-point formula, Pólya's count | `Framework/Polya.lean` | DONE, general (ADR-0018 phase 1) |
| Orbits by content (Pólya with weights): generating polynomial for every power action | `Framework/PolyaContent.lean` | DONE, general (ADR-0018 phase 2) |
| Two kinds of layers on any flip spec: `|G| · N_n = Σ_g hterm n (profileTwoKinds g)` | `Framework/TwoKinds.lean` (`card_mul_twoGen`) | DONE, general |
| Two-kind heterostacks by composition, every `n ≥ 1`: 1H/Janus 1H (`heteroPoly`) and MoS₂/WS₂ (`tmdPoly`) | `Instances/JAM/Heterostacks.lean` | DONE |
| PbO-type heterostacks, every `n ≥ 1`: FeSe/FeTe (`feTePoly`) and FeSe/Janus FeSeTe (`seTePoly`) | `Instances/PbO/Heterostacks.lean` | DONE |
| Pólya's theorem with weights; content in several kinds | `Framework/PolyaWeight.lean` (`polya_weight`, `kinds_poly`) | DONE, general (ADR-0018 phase 3) |
| Several kinds of layers on any flip spec; TMD family MoS₂/WS₂/MoSe₂/WSe₂, every `n ≥ 1` | `Framework/Kinds.lean` (`card_mul_kGen`), `Instances/JAM/TMD.lean` (`tmd4Poly`) | DONE |
| Stacks on a substrate by composition; FeSe/FeTe on FeSe, monolayer and bulk substrate, every `n` | `Framework/KindsSubstrate.lean` (`card_mul_subGen`), `Instances/PbO/SubstrateStacks.lean` (`subFeTePoly`, `bulkPoly`) | DONE |
| Constraints between adjacent layers: fixed points as walks (transfer matrices), Burnside; "adjacent rows differ" in closed form from the flip profile; close-packed stacks for every `n` | `Framework/Adjacency.lean` (`burnside_adj`, `FlipSpec.burnside_ne`), `Instances/ClosePacked/Stacks.lean` (`cp_count`) | DONE (ADR-0019 phase 1) |
| Periodic stacks with adjacency constraints (polytypes): rotations as twisted blocks, reflections cut open, Burnside; "adjacent rows differ" in closed form; close-packed polytypes against McLarnan's tables, `k ≤ 14`: Barlow packings and polar (ZnS) polytypes | `Framework/AdjacencyPeriodic.lean` (`burnside_periodic_ne`), `Instances/ClosePacked/Polytypes.lean` (`cpPoly_eq_sum_primitive`, `polarPoly_eq_sum_primitive`, closed forms for every `k`: `cpPoly_closed`, `polarPoly_closed`) | DONE (ADR-0019 phase 2) |
| Several kinds of layers on constrained stacks (geometric constraint, free kinds): Burnside by composition factorises into the fixed constrained stacks and the cycles of the layers; close-packed heterostacks, open and periodic (Barlow, ZnS), every `n` and `k` | `Framework/AdjacencyKinds.lean` (`hetero_poly`, `hetero_adj_poly`, `hetero_periodic_poly`), `Instances/ClosePacked/Hetero.lean` (`cpHetero_open`, `cpPolyHetero_closed`, `polarPolyHetero_closed`) | DONE (ADR-0019 phase 3, geometric case) |

### Numerical values (Closed-Form Theorem)

| n | PL | BPL/BU | BBU |
|---|---|---|---|
| 2 | 2 | 5 | 16 |
| 3 | 4 | 21 | 144 |
| 4 | 10 | 120 | 1776 |
| 5 | 25 | 666 | 20736 |
| 6 | 70 | 3960 | 249408 |
| 7 | 196 | 23436 | 2985984 |
| 8 | 574 | 140400 | 35838720 |

These are corollaries of the Closed-Form Theorem (`numOrbits_*`,
`numOrbits_values` in `Instances/JAM/ClosedForms.lean`); the Burnside sums
agree with the closed forms for every `n` (`burnsideSum*_eq`,
`Burnside/Enumeration.lean`).

BPL and BU have the same counts for every `n` for a structural reason
(`card_orbits_BPL_eq_BU_twist`, `Instances/JAM/Enumeration.lean`): their
profiles agree on the elements that keep the layer order and, on the
elements that reverse it, have the same **twisted sums** (for each value of
`|Fix(g²)|`, the same total of `|Fix(g)|`: `6 + 0 + 0 + 0 = 0 + 2 + 2 + 2`),
although `v` alone fixes 6 BPL rows and no BU row.

---

## 7. Commands

```bash
# Full build
lake build Strata

# Build under a memory cap (8G by default; MEM_MAX=10G to change it):
# a build that exceeds it is killed instead of freezing the machine
tools/build-capped.sh                  # = lake build Strata
tools/build-capped.sh Strata.Foo.Bar   # any target

# The framework tests (binary words; periodic stacks against the polytype literature)
lake build Test

# Check that there is no sorry
grep -rn "sorry" Strata/
```

---

## 8. History

- **Module system**: migration to the Lean module system; overall layout.
- **Core**: `Core/Action.lean`, `Orbits/Equivalence.lean`, `Core/Order.lean`
  (`chainLexLe_antisymm/total/trans`, `LinearOrder (Chain A r n)`),
  `Canonical/Computable.lean`.
- **JAM**: `Instances/JAM` (PL checked for `n = 2, 3, 4`), `ValidRows.lean`
  with the 4 binary alphabets, `ListPermEquiv.lean` and `jamEquiv_iff_cols`.
- **Burnside**: the 6 element classes of `G = S₃ × ℤ/2`, the Fixed-Point
  Table, numerical Burnside sums, the 10 subgroup classes.
- **General framework**: `ProductSpec` with an arbitrary site group
  (ADR-0015); square and rectangular cells; theory of alphabets.
- **One group** (2026-12-01/02, ADR-0016): `ColumnarSpec` with one group
  `G` and three homomorphisms; `ProductSpec` is its product case; generic
  results ported; the periodic stacks and necklaces of `Test/` without the
  trivial site group (phase 5).
- **Scaffold, restriction, slots** (2026-12-02, ADR-0017): the PbO/FeSe-type
  cell, lateral displacements, the layer group as a restriction, the
  substrate; twists (PbO, square, rectangle) and the BPL/BU case with no
  twist.
- **Pólya–de Bruijn** (2026-12-02, ADR-0018): the power action on colourings,
  de Bruijn's and Pólya's counts; the chains of every spec are power actions
  (cells or rows), and `burnside_cycles` is de Bruijn's formula. Phase 2:
  orbits by content (generating polynomials); two kinds of layers on any
  flip spec; heterostacks 1H/Janus and MoS₂/WS₂ (JAM), FeSe/FeTe and
  FeSe/Janus FeSeTe (PbO-type cell). Phase 3: Pólya's theorem with
  weights, several kinds of layers; the TMD family MoS₂/WS₂/MoSe₂/WSe₂.
  Phase 4: stacks on a substrate (monolayer and bulk FeSe).
- **Adjacency constraints** (2026-12-02, ADR-0019): stacks whose adjacent
  layers satisfy a relation; fixed points are walks (transfer matrices),
  reversals by the lower half. Phase 1: open stacks; "adjacent rows differ"
  in closed form; close-packed stacks `1, 1, 2, 3, 6, 10, 20, 36, 72, 136`.
  Phase 2: periodic stacks (polytypes), the constraint also between the
  last layer and the first; close-packed polytypes of period `k ≤ 14`,
  whose primitive counts are McLarnan's table
  (`1, 1, 1, 1, 2, 3, 6, 7, 16, 21, 43, 63, 129` for `k = 2, …, 14`);
  polar layers (no turning over): the ZnS polytypes
  (`1, 1, 1, 1, 2, 3, 6, 10, 18, 31, 59, 105, 198`). Closed forms for
  every period: `12k · N(k) = Σ_{d ∣ k} φ(d) T(d, k/d) + R(k)` (Barlow),
  `6k · N(k) = Σ_{d ∣ k} φ(d) T(d, k/d)` (ZnS). Phase 3: several kinds of
  layers under a geometric constraint; with `p_j = Σ_i X_i^j`, close-packed
  heterostacks `4N = 2ⁿ p₁^(n+1) + 0ⁿ p₁^(n+1) + 2^(⌊n/2⌋+1) p₁^((n+1) mod 2) p₂^⌊(n+1)/2⌋`
  and heteropolytypes `12k · N = Σ_{d ∣ k} φ(d) T(d, k/d) p_d^(k/d) + R(k)`.
- **Legacy removal** (2026-12-01, ADR-0012): the root-level legacy layer is
  retired; all results live in `Framework/`, `Instances/` and `Burnside/`.
- **Kernel only** (2026-12-01): every `native_decide` replaced by kernel
  decisions; numerical values become corollaries of the closed forms.

---

## 9. Next steps

See `docs/ROADMAP.md`.
