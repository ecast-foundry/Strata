# ROADMAP — Strata

Living document. Last updated: 2026-12-02.

## Context

- Solo project. Public repository: https://github.com/ecast-foundry/Strata.
- The CI (`.github/workflows/lean_action_ci.yml`) builds the library and
  publishes the API documentation to GitHub Pages.

## What is closed

| Result | File | Status |
|---|---|---|
| `G = S₃ × ℤ/2`, `\|G\| = 12` | `Instances/JAM/Spec.lean`, `Instances/JAM/Enumeration.lean` (`card_Gs`) | DONE |
| `G ≅ S₃ × ℤ/2` | `Instances/JAM/Canonical.lean` (`Gs`) | DONE |
| `~` is an equivalence relation | `JamEquiv` in `Instances/JAM/Canonical.lean` | DONE |
| Canonical Form Theorem (`κ` uniqueness) | `Framework/Canonical.lean` (`κ_eq_iff`), `Instances/JAM/Canonical.lean` | DONE |
| Column Theorem (column multisets) | `Framework/Columns.lean`, `Instances/JAM/Columns.lean` (`jamEquiv_iff_cols`) | DONE |
| Product Theorem (`κ` optimal, structural) | `Framework/Product.lean`, `Instances/JAM/Canonical.lean` (`κ_eq_min_κP`) | DONE |
| `List.Perm → Equiv.Perm (Fin 3)` bridge | `Framework/ListPermEquiv.lean` | DONE |
| Closed-Form Theorem, every `n ≥ 2`, 8 options | `Instances/JAM/Enumeration.lean`, `Instances/JAM/Extended.lean` | DONE |
| Fixed-Point Table, every `n` | `Instances/JAM/Marks.lean` | DONE |
| 6 conjugacy classes of **elements** of `G` | `Burnside/ElementClasses.lean` | DONE |
| 10 conjugacy classes of **subgroups** of `G` | `Burnside/SubgroupClasses.lean` | DONE |
| PbO/FeSe-type cell with the scaffold group (ADR-0017) | `Framework/Restrict.lean`, `Framework/Twist.lean`, `Instances/PbO/` | DONE (2026-12-02) |

See `README.md` §2 for the names of the results.

## Work log by area

### A. Algebraic Burnside

**Reduced (2026-11-30):** `Framework/FixedPoints.lean` proves, for every
columnar spec, `|X/G|·|G| = Σ_g ∏_{cycles O of t} #{w ∈ R | g^|O| • w = w}`
(`burnside_cycles`). What remained for the Closed-Form Theorem was instance data: the cycle
type of `Fin.revPerm` on `Fin n` and the row fixed-point counts per class.

Until 2026-12-01, `Burnside/Enumeration.lean` checked `burnsideSum* n =
closedFormNum* n` numerically for `n = 2..8` with `native_decide`; it is now
proved for every `n`.

- [x] Closed-Form Theorem for **all n ≥ 2**, the four binary options:
      `Instances/JAM/Enumeration.lean` (`card_orbits_PL/BPL/BU/BBU`),
      stated on the number of orbits itself (`|X_n/G|·12 = closedFormNum* n`).
- [x] Same for BPL, BU, BBU.
- [x] Algebraic version of the Fixed-Point Table for arbitrary `n`:
      `ColumnarSpec.card_fixed_flip` (`|Fix(g)| = aⁿ` or `b^(n/2)·a^(n%2)`, by cycles of
      the layers), with `a`, `b` the fixed rows of `g`, `g²`.
- [x] Closed-Form Theorem without `native_decide` (2026-12-01): the row counts are
      computed on the group, `#{fixed rows}·|Stab(b)| = #{x : (x⁻¹gx)•b = b}`
      (`Framework/FixedPoints.lean`, `card_fixed_orbit_mul`; JAM `orbitFix`),
      and checked by the kernel (`decide +kernel`, ~1 s per profile). The
      Closed-Form Theorem for the eight options and the BPL/BU Dichotomy depend only on `propext`,
      `Classical.choice`, `Quot.sound`; `Audit/Axioms.lean` guards it.
      Checking the profiles directly in the kernel (all `|Σ|³` rows) was
      tried and abandoned: minutes for options 7–8 (6859 rows).
- [x] Same for the square and rectangular cells (2026-12-01):
      `orbitFix`, `fixRows_eq_orbitFix`, `profile_eq_orbit`,
      `card_filter_mem_eq_fixRows_one` (`Framework/Flip.lean`). The values
      of `q`, the profiles, the orbit counts for every `n`, the failure of
      the Column Theorem on concrete rows and all (non-)isomorphism results of
      `Square/NonIso.lean` and `Rectangle/NonIso.lean` use only the
      standard axioms.
- [x] JAM marks of `Uᵢ` on `X_n` without `native_decide` (2026-12-01):
      `card_fixedSet_orbit_mul` (`Framework/FixedPoints.lean`) counts the
      rows fixed by a whole subgroup on the group; JAM `orbitMark`,
      `rowTripleOf_eq_orbit`. The eight `rowTriple_*` tables,
      `subgroupOf_closed` and the stabilizer checks of
      `Isomorphisms.lean` are kernel decisions, so `marks_*` (eight
      options, every `n`) and opt5 ≅ BPL, opt6 ≅ BU, opt7 ≅ opt8 use only
      the standard axioms.
- [x] Subgroup classifications and tables of marks without
      `native_decide` (2026-12-01), by **generation on a Cayley model**
      (`Framework/SubgroupLattice.lean`). A family of subgroups that
      contains `{1}` and is closed under adjoining one element contains
      every subgroup: `|L|·|G|` generations instead of the `2^|G|` subsets
      (65 536 for `D₄ × ℤ/2`). The kernel runs them on bit masks with the
      multiplication table stored as one natural number (GMP arithmetic);
      the table is checked once against the group. Marks:
      `cosetMark S T · |S| = #{x : x⁻¹Tx ⊆ S}` (`cosetMark_mul_card`),
      on masks `maskMark`. Applied to `S₃ × ℤ/2`
      (`Burnside/CayleyGZ2.lean`, `MarksTable`, JAM `SubgroupClassification`,
      `OrbitTypes`), `D₄ × ℤ/2` (`Square/Subgroups.lean`: 29 s, 1.1 GB) and
      `D₂ × ℤ/2` (`Rectangle/Subgroups.lean`, `OrbitTypes`). The orbit row
      marks (`orbitMark`, `rowTripleOf_eq_orbit`) are now generic
      (`Alphabets/SubgroupMarks.lean`). `Audit/Axioms.lean` guards 71
      theorems.
- [x] Row-level facts of JAM without `native_decide` (2026-12-01), on the
      orbit of the base row instead of all `|Σ|³` rows. Explicit row sets
      and counts (`Spec`, `Extended`): the twelve rows `jamElt x • b`
      (`orbitRows`), against an explicit set by `orbit ⊆ V` and
      `|V| ≤ |orbit|`. Token descriptions (`RowOrbits`, `Extended`):
      `mem_generated_singleton_iff` (fully symmetric), so `w ∈ R ↔ tokens w`
      is the tokens of `b` or of `v • b` (`mem_rowsOf_iff_tokens`).
      Minimal alphabets (`Minimal`): `≈` only depends on the valid rows
      (`synEquiv_of_forall_mem`, `eq_of_synEquiv_of_witness` in
      `Alphabets/Minimal.lean`), so support, separation and the Janus
      equivalence are checked on the twelve orbit rows. `Slots`,
      `Chirality`, `VerticalSlots`: plain `decide +kernel`.
      `Audit/Axioms.lean` guards 105 theorems. 
- [x] **No `native_decide` left** (2026-12-01). The numerical examples are
      corollaries: the Fixed-Point Table for every `n` (`Instances/JAM/Marks.lean`,
      `card_fixed_*` from `card_fixed_flip` and the profiles of the six
      classes), the Burnside sums equal the closed forms for every `n`
      (`burnsideSum*_eq`, by parity and `ring`), and the number of
      configurations of the four binary options is `closedForm / 12` for
      every `n ≥ 2` (`numOrbits_*`, values for `n ≤ 8` in
      `JAM/ClosedForms.lean`). The separate hand-written enumerations
      (`applyG'`, `allFuns`, `chainToNatList`, `K = Bool`) were removed.
      `Audit/Axioms.lean` guards 118 theorems.

### B. BPL/BU Dichotomy

> For n ≥ 2, `X_n^BPL` and `X_n^BU` are isomorphic as G-sets iff n is
> even.

- [x] Odd case ("only if"): `Instances/JAM/Dichotomy.lean`,
      `not_chainsEquiv_BPL_BU_odd` (`|Fix(v)|` = `6^(k/2)·6` vs `0`). Also
      `not_rowsEquiv_BPL_BU`, `card_orbits_BPL_eq_BU`,
      `fixed_BPL_eq_BU_even` (equal fixed-point counts of every `g` for
      even `n`).
- [x] Even case ("if"): `Alphabets/SubgroupMarks.lean` (marks of subgroups
      on chains) + Marks Lemma; `bpl_bu_dichotomy` (the full dichotomy).
- [x] The marks argument (Marks Lemma) is available: `Alphabets/Marks.lean`.

- [x] Structural reason for the equal BPL/BU counts (2026-12-01):
      `sum_fixOfProfile_eq_of_twist` (same order-keeping part and same
      twisted sums ⇒ same Burnside sum for every `n`) and
      `card_orbits_BPL_eq_BU_twist` (every `n`, not only `n ≥ 2`).

### C. Extended options 5–8

`Instances/JAM/ValidRows.lean` covers options 1–4 (PL, BPL, BU, BBU)
only. Options 5–8 use the extended alphabet (`*x`, `(+x-y)`).

- [x] Done (2026-11-30), `Instances/JAM/Extended.lean`: rows of options
      5–8 generated by one base row each, `q = 6, 6, 12, 12`, token
      multisets of each option, `opt5Rows_sign` (option 5 is sign-invariant),
      profiles equal to those of BPL, BU, BBU, BBU, and the Closed-Form Theorem for all
      `n ≥ 2` (`card_orbits_opt5` … `card_orbits_opt8`).

### D. The canonical filtering algorithm

- [x] `Framework/Filter.lean`: `filterByKey` (keep the first element with
      each key), `filterCanonical`; completeness, non-redundancy, sublist;
      same output with the computable key (`κList`) and with the fast key
      of the Product Theorem; `length_filterCanonical` (one element per orbit).
- [x] `Instances/JAM/Filter.lean`: on all valid chains, the filter returns
      the Closed-Form count, for the eight options.
- [ ] The cost bound `O(m · |K| · k)` is not formalized (needs a cost
      model); correctness is.
- [x] Computable `κ`: `Framework.κList` equals `κ` when the list contains
      the whole group (`κList_eq_κ`). The JAM-only `κComputable` was removed
      (2026-12-16, ADR-0021).

### E. USCI-CF and chiral/achiral split

- [x] Sign-twisted Burnside, in general (any index-2 subgroup):
      `Alphabets/Chirality.lean` (`card_mul_numAchiral`,
      `card_mul_numChiral`, `numAchiral_add_numChiral`).
- [x] JAM: `Instances/JAM/Chirality.lean` (explicit achiral counts for the
      four binary profiles; BPL and BU have the same split for all `n`;
      BBU with odd `n` has no achiral stacking).
- [x] Any flip spec (2026-12-03): `Alphabets/FlipChirality.lean`
      (`G⁺ = ker ε`, `ColumnarSpec.achiral_of_profile`); square, rectangular and PbO-type options in
      `Instances/{Square,Rectangle,PbO}/Chirality.lean` (FeSe-type stacks
      split as the adjacent-planar square option; every Janus stack with an
      odd number of layers is chiral; polar and antipolar layers, with Fe
      displaced in the plane, split alike: `achiral_polar`,
      `achiral_antipolar`).
- [x] Homospheric / enantiospheric classification of the 10 subgroup
      classes (`sphericity`).
- [x] USCI-CF, phase 1: marks of all ten subgroup classes on `X_n` for
      every `n` and every option (`Instances/JAM/ChainMarks.lean`; generic
      `mark_chains_of_rev_all` for odd `n`). Four distinct tables; options
      5 ≅ BPL, 6 ≅ BU, 7 ≅ 8 as `G`-sets for every `n`
      (`Instances/JAM/Isomorphisms.lean`).
- [x] USCI-CF, phase 2: `mark_map_conj` (marks are conjugation invariant),
      `exists_equiv_of_marks_reps` (Marks Lemma with representatives);
      `Instances/JAM/SubgroupClassification.lean`: every subgroup of `G` is
      conjugate to exactly one `Uᵢ` (Subgroup Classification);
      `exists_equiv_of_tables`; BBU ≅ option 7 for every `n`.
- [x] USCI-CF, phase 3: `Alphabets/OrbitTypes.lean` (marks add up over
      orbits; orbits with conjugate stabilizers have equal marks);
      `Instances/JAM/OrbitTypes.lean`: model orbits `G/Uᵢ` (subsets of `G`
      under translation), `modelMark_eq` (link with `MarksTable.lean`),
      `marks_system` (`β_X(Uⱼ) = Σᵢ aᵢ(X) M(G/Uᵢ, Uⱼ)`), and the
      multiplicities for every `n ≥ 2` and the eight options (`usci_*`).

### F. Burnside ring and table of marks

- [x] Rename `Burnside/SubgroupClasses.lean` → `Burnside/ElementClasses.lean`.
- [x] New `Burnside/SubgroupClasses.lean`: the 10 conjugacy classes of
      **subgroups** of `G`. See
      [ADR-0014](../adr/0014-subgroup-classes-burnside-ring.md).
- [x] Compute the 10×10 table of marks:
      `Burnside/MarksTable.lean`, `marksTable_eq_expected` (kernel, on the
      Cayley model since 2026-12-01; the classification is complete:
      `subgroup_classification`).
- [x] Marks Lemma (classification of finite G-sets by marks), in general:
      `Alphabets/Marks.lean`, `exists_equiv_iff_marks`.
- [x] Prerequisite for **B** and **E** (both closed).

### H. General site group `P ≤ S_r` (ADR-0015, implemented)

- [x] JAM is one instance of a general framework in which `P` is any group
      acting on the sites (`Framework/ProductSpec.lean`, `ProductSpec`, the
      `ColumnarSpec` of ADR-0015, renamed by ADR-0016); square
      cells (`D₄ ≤ S₄`) and rectangular cells (`D₂ ≤ S₄`) are the first
      `P < S_r` instances (`Framework/Flip.lean`, `Instances/Square/`,
      `Instances/Rectangle/`). All steps of the migration plan of
      [ADR-0015](adr/0015-columnar-spec-general-site-group.md) are done
      (2026-12-01). Supersedes the target of **G** below.

### I. Theory of alphabets (started 2026-11-30)

Derive token alphabets and valid rows from the geometry instead of
choosing them by hand. Planned theorems: A (alphabet = configuration
space of a slot model), B (row systems = unions of row orbits),
C (minimal alphabet, unique up to iso), D (row-level vs chain-level
equivalence; BPL/BU; table of marks).

- [x] A for JAM: `Alphabets/Slots.lean` (generic slot model,
      `SlotModel.toSpec`), `Instances/JAM/Slots.lean` (`tokenEquiv`,
      `tokenEquiv_smul`: the extended alphabet and `Token.sign` are the
      configurations of the slots `{+, 0, −}` with `0` excluding `±`).
- [x] B: `Alphabets/RowOrbits.lean` (`rowSystemOrderIso`: row systems ≃o
      sets of row orbits; `card_rowSystems`; `ofInvariant`;
      `sameOrbit_iff_tokens`: for `P = S_r`, row orbits are `K`-classes of
      token multisets). `Instances/JAM/RowOrbits.lean`: the four binary
      options as classes of token multisets.
- [ ] Annotated enumeration of all row orbits for new geometries (likely
      in Laminar).
- [x] D, first part: `Alphabets/Equivalence.lean` (row-level ⇒ chain-level
      for every `n`; equivariant bijections preserve fixed-point counts)
      and the BPL/BU separation above.
- [x] D, second part: Marks Lemma (`Alphabets/Marks.lean`).
- [x] Marks of subgroups on chains (`Alphabets/SubgroupMarks.lean`);
      BPL/BU Dichotomy complete (`Instances/JAM/Dichotomy.lean`, `bpl_bu_dichotomy`).
- [x] C (minimal alphabet): `Alphabets/Minimal.lean` (syntactic
      congruence `≈`: validity depends only on classes, `≈` is the coarsest
      such relation, compatible with `K`; unused tokens form one class).
      `Instances/JAM/Minimal.lean`: options 1–6 and 8 are minimal (the
      support); in option 7 the two Janus orientations are interchangeable
      (`synEquiv_opt7_janus`).
- [ ] Square cell: pending confirmation of the "double buckling" (the
      literature points to FeSe/PbO-type layers instead; see **K**).

### K. One group with three homomorphisms (ADR-0016, 2026-12-01/02; phases 1–5 done)

FeSe/PbO-type layers (P4/nmm): the operation that turns a layer over (the
`n`-glide, the inversion or `-4`) permutes the sites, so `G` is not
`P × K` in the sense of `ProductSpec`.

- [x] Phase 1: `Framework/Spec.lean`: `ColumnarSpec` with one group `G`
      and `siteAct`, `tokenAct`, `layerAct`; the former `ColumnarSpec` is
      `ProductSpec` (`Framework/ProductSpec.lean`), whose chains, rows and
      row systems are those of `ProductSpec.toSpec` (`G = P × K`).
- [x] Phase 2: the generic results stated for `ColumnarSpec`, in place
      (no duplicates): Burnside by cycles (`FixedPoints`), the Canonical
      Form Theorem and the order on chains (`ColumnarSpec.κ_eq_iff`),
      row-level ⇒ chain-level equivalence (`Alphabets/Equivalence`),
      marks of subgroups on chains, cases (A) and (B), with
      `layerKer = ker layerAct` (`Alphabets/SubgroupMarks`), row orbits and
      Theorem B (`Alphabets/RowOrbits`), and the minimal alphabet, now
      compatible with all of `G` (`smul_subst`, `synEquiv_smul`,
      `smul_mem_support` in `Alphabets/Minimal`). Product statements use
      them through `ProductSpec.toSpec`; `toSpec_siteAct/tokenAct/layerAct`
      translate when a `rw` needs it. (The restatements of the Burnside lemmas
      for `ProductSpec` were removed on 2026-12-16, ADR-0022.) Still on `ProductSpec`, for phase 3:
      Product and Column Theorems, flip specs, the row-triple marks
      (`rowTripleOf`, which reads "keeps the layers" off the `K` factor)
      and the token multisets of fully symmetric specs.
- [x] Phase 3: the Product Theorem for a subgroup (`κ_sub`: if
      `G = N · T`, `κ a = min_{t ∈ T} κ_N (t • a)`, `Framework/Product.lean`);
      the Column Theorem for one group (`ColumnarSpec.equiv_iff_cols`: a
      site subgroup `N`, fixing layers and atoms, with image all of `S_r`,
      and `G = N · T`), from which the product Column Theorem is now
      derived (`N = P × 1`, `T = 1 × K`); flip specs of one group
      (`ColumnarSpec.IsFlip ε`: layers reversed along `ε : G →* ℤ/2`, any
      action on sites and atoms) with fixed chains, Burnside, profiles and
      `orbitFix` (`Framework/Flip.lean`); `FlipSpec` is the case `ε = snd`
      and its `card_fixed_flip`, `fixRows_eq_orbitFix` are corollaries.
      Guarded in `Audit/Axioms.lean`.
- [ ] Left on `FlipSpec`/`ProductSpec` until a one-group instance needs
      them: the obstructions and the free-row dichotomy
      (`Alphabets/FlipMarks.lean`), the marks from row triples
      (`rowTripleOf`, `mark_chains_eq_chainMarkOf`), and the token
      multisets of fully symmetric specs (`Alphabets/RowOrbits.lean`).
- [x] Phase 4 (ADR-0017), closed 2026-12-02: the FeSe/PbO-type cell with
      the group of the scaffold; ADR-0017 §1–3 implemented.
      `Framework/Restrict.lean` (`ColumnarSpec.restrict` to a subgroup,
      `RowSystem.restrict`, `card_orbits_le_restrict`, `IsFlip.restrict`) and
      `SlotModel.toColumnarSpec` (slots acted on by one group through its
      linear part; `toSpec_toSpec`: the product case).
      `Instances/PbO/`: the group `T ⋊ 4/mmm` (order 64) as a fibre
      product of two `D₄` over `ℤ/2`, times `⟨m_z⟩` (`Group.lean`); the
      consistency check `card_orbits_vertical` against the square cell
      and FeSe-type, Janus rows (`Vertical.lean`); closed forms
      `orbits_fese`, `orbits_janus` (`Stacks.lean`). Guarded.
      In-plane displacements: `Displacements.lean` (slots `{0, ±z, ±x, ±y}`
      under 4/mmm, `C₂z` acts on the atoms; the vertical model embeds with
      the same counts, by `Framework/AlphabetMap.lean`, `card_orbits_map`)
      and `Lateral.lean` (polar and antipolar Fe displacements: different
      orbits, same counts for every `n`, closed form). Guarded.
      Layer groups as stabilizers (`LayerGroup.lean`, via
      `profile_restrict`): FeSe and Janus closed forms with registries
      distinguished; FeSe shows a shift by one layer
      (`orbits_fese_layer_eq_succ`). Guarded.
      The shift explained (`Substrate.lean`, `Framework/Substrate.lean`):
      registries distinguished = a stack on a substrate
      (`card_orbits_prod_eq_stabilizer`), and a substrate is not one more
      layer (`not_equiv_substrate`): an equality of Burnside sums, not a
      bijection. Guarded.
      Polar vs antipolar (`Twist.lean`, `Framework/Twist.lean`): not
      isomorphic `G`-sets, but isomorphic up to the automorphism that
      exchanges `m_z` and the inversion (`card_orbits_twist`). Guarded.
      Square adjP/diagB is the same phenomenon (`Square/Twist.lean`:
      outer automorphism of `D₄` with `m_z ↦ m_z · C₂`;
      `card_orbits_twist` now takes two specs). Guarded.
      The open question answered: not every equality of counts is a
      twist (`JAM/NoTwist.lean`, `no_twist_BPL_BU`: every automorphism of
      `S₃ × ℤ/2` fixes the central `v`). Guarded.
      Rectangle (`Rectangle/Twist.lean`): the six pairs with equal counts
      (three planar, three buckled) are twists by `swapD2 a b × id`, an
      outer automorphism of `D₂ × ℤ/2` exchanging two involutions of `D₂`.
      Guarded.
      Symmetry types (2026-12-16, `OrbitTypes.lean`): with vertical slots the
      scaffold acts through `D₄ × ⟨m_z⟩`, so the types are preimages of the
      27 classes of the square cell (`card_type_comap`). Eight occur, for
      FeSe-type and Janus layers; `types_fese`, `types_janus` count them for
      every `n ≥ 1`. Checked against spglib outside Lean (473 stacks).
      Guarded. With in-plane displacements `C₂z` moves the atoms, and the
      subgroups of the group of order 64 would be needed: open.
- [x] Phase 5: periodic stacks on `ColumnarSpec`, without the trivial
      site group: `stackSpec n Γ ρ χ` has `G := Γ`, `siteAct := 1`
      (`Test/Stack*.lean`); all statements unchanged except that group
      elements are `h` instead of `(1, h)`. Likewise the necklaces and
      bracelets (`periodicSpec`, `Test/Necklace*.lean`: `G := H × ℤ/2`).
      `Test/BinaryWords.lean` keeps `P = S₁`: it is a `FlipSpec`, whose
      own structure has a site group.

Left out of phase 4, each its own instance or direction:

- [x] SnSe by its interfaces (2026-12-16, `Test/InterfaceWords.lean`): with
      `D` registries that read the same from both sides, `m + 1` layers give
      `(D^m + D^⌈m/2⌉) / 2` stacks. For `D = 4`: 4, 10, 40, 136, 544, the
      count of the buckled options of the rectangular cell
      (`snse_eq_rectB`).
- [ ] SnSe by its layers: tokens for the in-plane polarization and a row
      system whose neighbours realize the four registries.
- [ ] Layers made of several sublayers (BiOCl-type: several slots per
      column), allowed by the slot model but not instantiated.
- [ ] Supercells (√2×√2 stripe orders, √5×√5 vacancy order of K₂Fe₄Se₅):
      another `r` and another group each.
- [x] Bridge to Pólya–de Bruijn, phase 1 (ADR-0018, 2026-12-02):
      `Framework/Polya.lean`. `PowerSpec` (a group acting on a domain and
      on colours, the power action on `D → C`); de Bruijn's fixed-point
      formula `PowerSpec.card_fixed` (from `card_semiconj`), Pólya's count
      `card_fixed_of_col_eq_one`, `PowerSpec.burnside`. Chains as power
      actions in two views: cells (`Fin k × Fin r → A`,
      `ColumnarSpec.card_orbits_toPower`) and rows (`Fin k → R`,
      `RowSystem.card_orbits_toPower`); `burnside_cycles_via_power`
      re-derives `burnside_cycles` from de Bruijn's formula. Guarded.
- [x] Pólya–de Bruijn, phase 2 (ADR-0018, 2026-12-02): orbits by content.
      `Framework/PolyaContent.lean`: weighted Burnside (`sum_fixed_weight`),
      weighted de Bruijn (`PowerSpec.sum_fixed_content`), the generating
      polynomial (`content_poly`, `coeff_content_poly`), products over the
      cycles of an involution and of the layer reversal.
      `Instances/JAM/Heterostacks.lean`: stacks of 1H and Janus 1H layers by
      number of Janus layers, `12 N_n = (12X+6)ⁿ + c_n (12X²+6)^⌊n/2⌋` for
      every `n ≥ 1` (`heteroPoly`); `P₂`, `P₃` explicit; no Janus layer =
      BPL count (`hetero_no_janus`). Guarded.
- [x] Two kinds of JAM layers in general (2026-12-02): `twoGen`,
      `twelve_mul_twoGen` (any two base rows that no symmetry relates);
      MoS₂/WS₂ (`[+0, *0, (+2−2)]`, `[+0, *1, (+2−2)]`):
      `12 N_n = (6X+6)ⁿ + c_n (6X²+6)^⌊n/2⌋` (`c_n` = 4 even, `6X+6` odd,
      `tmdPoly`); `P₂ = 5X²+6X+5`, `P₃ = 21X³+57X²+57X+21`; no WS₂ = BPL
      (`tmd_no_w`). Guarded.
- [x] Two kinds on any flip spec (2026-12-02): `Framework/TwoKinds.lean`
      (`card_mul_twoGen`; JAM is a flip spec, `jam_isFlip`). Orbit lists
      for the kernel: `orbitFix_eq_list`, `reach_of_card`,
      `profileTwoKinds_eq_list` (the group of order 64 is too large for
      `orbitFix` four times per element).
- [x] PbO-type heterostacks (2026-12-02), scaffold group:
      `Instances/PbO/Heterostacks.lean`. FeSe/FeTe:
      `16 N_n = (4X+4)ⁿ + 2(2X+2)ⁿ + c_n (4X²+4)^⌊n/2⌋` (`c_n` = 6 even,
      `8X+8` odd, `feTePoly`); `P₂ = 3X²+3X+3`, `P₃ = 7X³+17X²+17X+7`; no FeTe
      = FeSe-type count (`fete_no_te`). FeSe/Janus FeSeTe:
      `16 N_n = (8X+4)ⁿ + 2(4X+2)ⁿ + c_n (8X²+4)^⌊n/2⌋` (`c_n` = 6, 8,
      `seTePoly`); `P₂ = 9X²+6X+3`, `P₃ = 40X³+64X²+30X+7`. Guarded.
- [x] Stacks on a substrate (2026-12-02, ADR-0018 phase 4):
      `Framework/KindsSubstrate.lean` (`card_mul_subGen`: pairs (substrate,
      stack), `|G| N_n = Σ_g s(g) · kterm`). `Instances/PbO/SubstrateStacks.lean`:
      FeSe/FeTe on a substrate that can be turned over (`subFeTePoly`,
      `4 N_n = (4p₁)ⁿ + (2p₁)ⁿ + c_n (4p₂)^⌊n/2⌋`) and four kinds on a bulk
      substrate, polarity of Janus included (`bulkPoly`,
      `2 N_n = (4p₁)ⁿ + (2p₁)ⁿ`). Guarded.
- [x] Several kinds (2026-12-02, ADR-0018 phase 3): Pólya's theorem with
      weights (`Framework/PolyaWeight.lean`, `polya_weight`; several kinds in
      `MvPolynomial`, `kinds_poly`), stacks of several kinds on any flip spec
      (`Framework/Kinds.lean`, `card_mul_kGen`); the TMD family MoS₂, WS₂,
      MoSe₂, WSe₂ (`Instances/JAM/TMD.lean`):
      `12 N_n = (6p₁)ⁿ + c_n (6p₂)^⌊n/2⌋` (`tmd4Poly`), `N₂ = 3p₁² + 2p₂`.
      Guarded.

### J. Other geometries (started 2026-11-30)

- [x] `Framework/Flip.lean`: flip specs (any site group `P`, any alphabet
      with a vertical reflection, `K = ℤ/2` reversing the stack) with the
      generic Burnside/profile machinery.
- [x] `Alphabets/VerticalSlots.lean`: vertical buckling with `2L + 1` heights
      (`L = 1` is JAM), usable with any flip spec.
- [x] Square cell (`P = D₄` on four corners, vertical buckling):
      `Instances/Square/Spec.lean` (the Column Theorem fails:
      `square_not_fullySymmetric`, `square_cols_not_complete`);
      `Instances/Square/Options.lean` (illustrative options: adjacent and
      diagonal pairs, planar and buckled; `q`, a concrete failure of the Column Theorem,
      profiles, orbit counts for every `n`).
- [ ] Physical options for the square cell (need input).
- [x] Rectangular cell (`P = D₂ = {1, r², sr¹, sr³} ≤ D₄`, `|G| = 8`):
      `Instances/Rectangle/Spec.lean` (the Column Theorem fails),
      `Instances/Rectangle/Options.lean` (long edge, short edge, diagonal,
      planar and buckled; `short_not_long`: adjacent pairs split into
      long-edge and short-edge orbits; one profile per family, so equal
      counts for every `n`), `Instances/Rectangle/NonIso.lean`: the three
      planar options are pairwise non-isomorphic for every `n ≥ 1`; the
      three buckled ones are pairwise isomorphic **iff `n` is even** (a
      BPL/BU-type dichotomy among three options). Generic tests in
      `Alphabets/FlipMarks.lean` (`not_chainsEquiv_of_keep`,
      `not_chainsEquiv_of_rev`, `chainsEquiv_iff_even_of_free`).
- [x] Subgroup classes and table of marks of `D₂ × ℤ/2`:
      `Instances/Rectangle/Subgroups.lean`. The group is abelian
      (`≅ (ℤ/2)³`): 16 subgroups in 16 classes (`rect_conj_trivial`),
      Marks Lemma with the 16 representatives, the 16 × 16 table, lower
      triangular, with the abelian closed form `M(G/Wᵢ, Wⱼ) = 8/|Wᵢ|` if
      `Wⱼ ≤ Wᵢ` else `0` (`rectMarkTable_eq_ite`). Checks in ~5 s.
- [x] Orbit types of the six rectangular options, for every `n ≥ 2`:
      `Instances/Rectangle/OrbitTypes.lean` (`types_*`). Planar: every
      stacking keeps the in-plane symmetry `m` fixing its rows; only `⟨m⟩`,
      `⟨m, v⟩` and (even `n`) one more type occur. Buckled: no symmetry or a
      single flip; for even `n` the three options have identical type
      counts, for odd `n` only the option's own flip occurs. Generic tools:
      `Alphabets/SubgroupMarks.lean` (`mark_chains_eq_chainMarkOf`: marks
      of any subgroup on chains, for any spec whose layer group reverses
      the stack; `mark_chains_flip` in `FlipMarks.lean` for flip specs) and
      `Alphabets/OrbitTypes.lean` (`marks_system_of_table`: the
      Burnside-ring identity for any finite group and any classification).
- [x] JAM's `ChainMarks`/`OrbitTypes` rewritten on the generic tools
      (2026-12-01): `mark_Usub` is `mark_chains_eq_chainMarkOf` with
      `jam_layerAct_rev`; `orbitMult`/`marks_system` are `classMult`/
      `marks_system_of_table`. Same statements (`marks_*`, `usci_*`).
- [x] Subgroup classes and table of marks of `D₄ × ℤ/2` (order 16):
      `Instances/Square/Subgroups.lean` (35 subgroups in 27 classes,
      classification and uniqueness, Marks Lemma with the 27 representatives,
      the 27 × 27 table of marks, lower triangular, linked to marks of
      `G`-sets). Builds in ~35 s (two 2¹⁶-subset enumerations, ~12 s each).
- [x] Adjacent-planar and diagonal-buckled are **not** isomorphic for any
      `n ≥ 1` despite equal orbit counts: `Instances/Square/NonIso.lean`
      (`not_chainsEquiv_adjP_diagB`). The diagonal reflection `(s r⁰, 1)`
      keeps the layers and fixes 0 adjacent rows and 2 diagonal-buckled
      rows, hence `0` vs `2ⁿ` chains (a single element suffices; the table
      of marks is not needed).
- [ ] Lateral buckling: atoms acted on by `P` too (one group `G` with three
      homomorphisms), pending physical confirmation.
- [ ] Constraints between adjacent layers (transfer matrices), periodic
      stacking (polytypes): ADR-0019 (accepted 2026-12-02). Phase 1 open
      stacks [x] (`Framework/Adjacency.lean`, close-packed stacks
      `cp_count`); phase 2 periodic [x] (2026-12-02;
      `Framework/AdjacencyPeriodic.lean`, close-packed polytypes against
      McLarnan's tables, Barlow and polar ZnS, closed forms for every `k`,
      `Instances/ClosePacked/Polytypes.lean`); phase 3 composition with
      adjacency: geometric case [x] (2026-12-02; `Framework/AdjacencyKinds.lean`,
      close-packed heterostacks, `Instances/ClosePacked/Hetero.lean`); a rule
      that depends on the kinds [ ] (weighted transfer matrices, with the JAM
      rule).

- [x] Framework test (2026-12-01): `Test/BinaryWords.lean`, a separate
      `Test` library (built by default). One site, `Bool`, `σ = not`:
      chains are binary words, `v` is reverse-complement, and the framework
      reproduces the classical count `(2ⁿ + 2^(n/2))/2` (even `n`), `2ⁿ⁻¹`
      (odd `n`) for every `n`.

- [x] Periodic stacks, level 1 (2026-12-01): `Test/Necklaces.lean`. The
      polytype literature (McLarnan 1981; Salzmann et al., Acta Cryst. A82,
      2026) counts periodic stackings (necklaces). Without changing the
      framework, one spec per period `k` with layer group `D_k × ℤ/2`
      (bracelets) or `ℤ/k × ℤ/2` (necklaces), colours interchangeable,
      reproduces OEIS A000011 and A000013 for `k ≤ 8` (kernel, ~45 s, 3 GB),
      and these are the divisor sums of the primitive counts in Salzmann et
      al.'s Table 1 (A000046, A000048).
- [x] Periodic stacks, level 2: closed forms for every `k` (2026-12-01).
  - [x] Framework (`Framework/Cycles.lean`): the periods of the cycles of a
        permutation add up to the number of points
        (`sum_minimalPeriod_cycles`); cycles of equal length
        (`prod_cycles_of_period_eq`).
  - [x] Necklaces (`Test/NecklaceForms.lean`, `necklaces_closed`):
        `2k · N(k) = Σ_{d ∣ k} φ(d) (2^(k/d) + [d even] 2^(k/d))` for every
        `k` (rotations have cycles of length `ord(a)`; `ℤ/k` has `φ(d)`
        elements of order `d`).
  - [x] Framework: intertwining an involution
        (`card_semiconj_involution`: `a` fixed points and `(|ι| − a)/2`
        pairs) and invariance under conjugation (`card_semiconj_conj`).
  - [x] Bracelets (`bracelets_closed`): `4k · B(k) = 2k · N(k) + k · 2^(k/2+1)`;
        every reflection is conjugate to `Fin.rev` or (even `k`, even `i`)
        to `x ↦ −x`, and both classes contribute `2^(k/2+1)`.
- [x] Periodic stacks, level 3 (2026-12-01): primitive counts.
      `Framework/OrbitCount.lean` (orbits along a surjective homomorphism
      and a compatible bijection; splitting orbits by an invariant
      function). `Test/NecklacePrimitive.lean`: the minimal period is
      invariant; stacks of length `k` and minimal period `d` correspond to
      primitive stacks of length `d` (repetition, compatible with
      `D_k → D_d`); `B(k) = Σ_{d∣k} B_prim(d)`, `N(k) = Σ_{d∣k} N_prim(d)`;
      Möbius inversion; Salzmann et al.'s Table 1 reproduced for
      `k = 1, …, 15`.
- [x] Periodic stacks, level 4, first part (2026-12-01):
      `Test/StackOptions.lean`. One spec `stackSpec n Γ ρ χ` (positions
      through `ρ : Γ →* D_k`, the two choices through `χ : Γ →* ℤ/2`) for
      the options `R` (A000031), `R + F` (A000029) and `R + FC`, the
      Hägg type of close packings (turning over swaps `+` and `−`, the
      periodic analogue of the buckled options). Closed forms for every
      `k`; `haggs_eq_necklaces_of_odd`: for odd `k` the Hägg type has as
      many stacks as `R + C`; it fails for even `k ≥ 6`. Generic lemmas
      `card_semiconj_rot`, `card_semiconj_refl`.
- [x] Periodic stacks, level 4, isomorphisms (2026-12-01):
      `Test/StackIsomorphisms.lean`. With group `D_k` an option is a
      homomorphism `χ : D_k →* ℤ/2` (four for even `k`: `F`, `X` and the
      alternating `Y`, `Z`, where one rotation step swaps the choices).
      For even `k` swapping the choice at the odd positions is an
      equivariant bijection (`gauge_smul`): `Y ≅ F`, `Z ≅ X`
      (`card_orbits_alt_eq_base`, `alt_zero_eq_flips`, `alt_one_eq_haggs`).
      `F` and `X` are never isomorphic (`haggs_lt_flips`,
      `flips_not_equiv_haggs`). For every even `k`, two options are
      isomorphic iff they agree on `χ(s)` (`optIso_iff`): exactly two
      `G`-sets.
- [x] Periodic stacks, chiral/achiral split (2026-12-01):
      `Test/StackChirality.lean`, the framework's sign-twisted Burnside for
      the rotations (index 2 in `D_k`). `k · a_F(k) = Σ_i |Fix(sr i)|`,
      `k · a_X(k) = [k even] (k/2) 2^(k/2)`; for odd `k` every Hägg-type stack
      is chiral (`haggs_achiral_odd`, `haggs_chiral_odd`), the periodic
      analogue of BBU with odd `n`.
- [x] Periodic stacks, orbit types (2026-12-01): `Test/StackTypes.lean`,
      with `Alphabets/ChiralityTransport.lean` (achirality and achiral
      orbit counts transported along a compatible bijection; split along an
      invariant function). The type of a stack is its minimal period
      `p ∣ k` and its chirality; for every `k` the number of orbits of each
      type is the number of primitive orbits of length `p` of that
      chirality (`types_count`, `types_achiral`, `types_chiral`), with
      Möbius inversion. For odd `k` no Hägg-type stack of any period is
      achiral (`haggs_types_chiral_odd`).
- [x] Periodic stacks, the two classes of reflections (2026-12-01).
      Hägg type (`Test/StackReflections.lean`): a reflection fixing a
      Hägg-type stack passes between layers, and an achiral one has even
      period (`hagg_refl_fix`, `hagg_achiral_type`), for every `k`.
      Non-polar (`Test/StackReflectionsF.lean`): the reflections fixing a
      stack are a coset of the rotations fixing it; even period gives one
      parity, odd period both in equal numbers (`refl_parity_even`,
      `refl_parity_odd`); counting stabilizers, for `k = 2^a q`:
      `T = 2^(k/2) − 2^((q−1)/2)`, `B = 2^(k/2−1) − 2^((q−1)/2)`,
      `M = 2^((q+1)/2)` (`classes_closed`).
- [x] Periodic stacks: the closure
      condition of close packings (`#+ − #−` divisible by 3) is a global
      constraint outside the columnar model. Closed (2026-12-02, ADR-0019
      phase 2): in the `A, B, C` alphabet the constraint is local and the
      period closes by itself (`Instances/ClosePacked/Polytypes.lean`).

### G. Migration and cleanup

- [x] Legacy root files removed (2026-12-01, ADR-0012): `Basic`,
      `GroupAction`, `Equivalence`, `Canonical`, `ColumnMultisets`,
      `KappaOptimal`, `Valid`, `Burnside`, and the placeholders
      `Algorithm`, `BPLBU`. The token alphabet moved to
      `Instances/JAM/Tokens.lean`; `ListPermEquiv.lean` to `Framework/`;
      `JamEquiv` is now defined on `jamSpec` chains
      (`Instances/JAM/Canonical.lean`). One chain type remains.
- [x] Align the two `κ` definitions: superseded by `Framework.κ` and
      `Framework.κList` with `κList_eq_κ` (ADR-0015).
- [x] Dependencies untangled (2026-12-16, ADR-0021): the unused
      instance-based layer removed (`Core/Action`, `Orbits/`, `Canonical/`,
      `JAM/Instances`); the tokens in `Alphabets/Tokens.lean`; the
      Fixed-Point Table in `Instances/JAM/Marks.lean`; the square and
      rectangular cells no longer import JAM.
- [x] One counting API (2026-12-16, ADR-0022): `fixRows`, `orbitFix`,
      `fixCount`, `profile`, `fixOfProfile` and the chiral split live once,
      in `ColumnarSpec`; `FlipSpec`, JAM and PbO give their `eps`.
- [x] Options given by their base row (2026-12-16, ADR-0023): `rowsOf b`,
      with `card_rowsOf`, `fixRows_rowsOf`, `profile_rowsOf`,
      `rowTripleOf_rowsOf`; used by JAM, the square, the rectangle, PbO and
      the close-packed stacks.

## Technical debt (non-mathematical)

- [x] `docs/adr/README.md`: full index (15 accepted; ADR-0014 and ADR-0015
      implemented 2026-12-01).
- [x] ADR-0007: aligned with actual implementation.
- [x] ADR-0009: renamed to `element-classes-explicit`, corrected
      citation and title (was incorrectly citing the Subgroup Classification for the
      6 element classes; now cites the Fixed-Point Table).
- [x] `Basic.lean`: `Token.sign` docstring added.
- [x] Removed `gitlog.txt`.
- [x] Warning migration in `Core/Order.lean`: `if_pos` → `ite_eq_left`,
      `if_neg` → `ite_eq_right` (migrated in a separate commit).
- [x] `Theory/Alphabets/` removed: the theory of alphabets lives in
      `Strata/Alphabets/` (§I).

## When (and only when) the formalization above is complete

- [x] One vocabulary for the article, Strata, canonJAM and Laminar
      (2026-12-03, ADR-0020): `docs/NOTATION.md`; Strata renamed to follow
      it; the Laminar blueprint `docs/laminar/BLUEPRINT.md`.
- [ ] Resolve `canonJAM` vs `Strata`: different artifacts.
- [ ] Zenodo DOI (direct upload, no GitHub required).
- [x] GitHub repo (2026-12-01): https://github.com/ecast-foundry/Strata.
- [ ] Mathlib PR for the multiset/permutation bridge
      (`Framework/Bridge.lean`, generalizing `ListPermEquiv`); a second
      candidate: the power action with de Bruijn's formula
      (`Framework/Polya.lean`, ADR-0018).
- [ ] Theory of alphabets (Theorems A–D): in progress, see §I.

## Known regressions / gotchas

- **`native_decide` fragility** (historical: no `native_decide` is left since
  2026-12-01): no new `example` in docstrings
  (ADR-0006). Cross-module instances require `public meta import` (see
  `Burnside/SubgroupClasses.lean`, ADR-0014).
- **`Burnside/ElementClasses.lean`**: was named `SubgroupClasses.lean`
  until 2026-11-15 (ADR-0009 Changelog). Implements the 6 **element**
  classes; the 10 **subgroup** classes are in the new
  `Burnside/SubgroupClasses.lean` (ADR-0014).
- **Zero-warnings claim**: verified from a clean build on 2026-12-01
  (`lake clean`, then `lake exe cache get` to restore Mathlib, which
  `lake clean` also removes, then `tools/build-capped.sh`): no errors, no
  warnings, 6 min. Repeat before publishing.
- **`![…]` under `native_decide`**: data indexed by `native_decide` run in
  the IR interpreter, where `![…]` (`Matrix.vecCons`/`Fin.cons`) is
  pathologically slow: one access to a 27-entry `![…]` of naturals takes
  ~20 s. Store such data as a `List` and index with `getD` (see
  `Instances/Square/Subgroups.lean`, 2026-12-01: > 20 min → 33 s).
- **Large `Decidable` instances through `ProductSpec.P`/`K`**: statements
  over the group of a spec may fail with "failed to synthesize Decidable"
  (instance term too large). Add shortcut `DecidableEq`/`Fintype`
  instances on the concrete group (as `GS` in `Square/Subgroups.lean`).
- **Instances of `ColumnarSpec` do not fire for a `ProductSpec`**:
  `ProductSpec.toSpec` is reducible, so a query about `S.toSpec.G` becomes
  one about `S.P × S.K`, which does not match an instance keyed on `S.G`.
  Restate such instances for `ProductSpec` (`MulAction`,
  `decidableMemGenerated` in `Framework/ProductSpec.lean`), passing the
  general one explicitly.
- **Kernel `decide` over all rows is slow** for large alphabets (options
  7–8: 19³ = 6859 rows, minutes). Count fixed rows of an orbit on the group
  instead (`card_fixed_orbit_mul`, `orbitFix`): seconds.
- **The kernel and `Finset`s**: `decide +kernel` on `Finset`s of group
  elements (quotients of lists, deduplicated by repeated comparisons) and
  on products of permutations (nested compositions, not shared) explodes in
  memory: the subgroup closure of `S₃ × ℤ/2` on `Finset`s took > 6 GB. Run
  such computations on a Cayley model with bit masks
  (`Framework/SubgroupLattice.lean`): 10 s, 1 GB.
- **Kernel memory per declaration**: the kernel keeps every value computed
  in one declaration. Split large checks into several declarations (see
  `sq_gen₁ … sq_gen₄` in `Square/Subgroups.lean`), and state a large table
  check as its own theorem rather than after `rw`/`revert` inside a proof
  (`sq_maskMark_eq`: 0.8 GB alone, 4.4 GB after `revert`).
- **Kernel and the enumeration of `Equiv.Perm (Fin 3)`**: quantify over the
  group with an explicit list of elements (`jamEltList`: swaps and their
  products) rather than `Finset.univ`, whose permutations are deep terms.
- **`∀ w ∈ V` over a `Finset` literal is slow in the kernel** (11 s for 12
  rows): prove `orbit ⊆ V` and compare cardinals instead
  (`mem_iff_mem_generated_single`).
- **Decidability and `jamSpec`**: instances are found up to reducible
  unfolding, which does not see through `jamSpec`. A literal token
  (`Token.pair 1 2 : Token (Fin 3)`) compared with `a : (jamSpec …).A`
  finds no `Decidable` instance; quantify over tokens as variables (see
  `synEquiv_opt7_janus`), and type row values as plain rows
  (`(jamRow …).symm`) when comparing them.
- **A filter equality with another `DecidablePred` instance** makes the
  kernel evaluate both filters on all rows to compare them (24 s): state
  such lemmas for any instance (`card_filter_mem_generated_single`).
- **Build memory**: `tools/build-capped.sh` runs `lake build` under a
  memory cap (8 GB by default), so a runaway build is killed instead of
  freezing the machine.

## Verification (before each commit)

```bash
tools/build-capped.sh            # lake build Strata, memory-capped
grep -rn "sorry" Strata/
git status --short
```

## Commit log (recent)

```
f612527 docs: mark 10 subgroup classes as done in ROADMAP and README
b08a393 chore: import Burnside.SubgroupClasses in the root module
111b431 feat(burnside): add the 10 subgroup conjugacy classes of S₃ × ℤ/2
80df9d7 docs: fix element-vs-subgroup ADR confusion, update index and README/ROADMAP
95b1f93 refactor(burnside): rename SubgroupClasses → ElementClasses
4a57c67 chore: remove duplicate ROADMAP.md from root
...
```
