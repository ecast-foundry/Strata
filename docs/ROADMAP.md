# ROADMAP — ColumnarGSets

Living document. Last updated: 2026-11-15.

## Context

- Solo project, no collaborators, no remote.
- The formalization is **in progress**, not finished. The paper
  (`CG-Sets.tex`) describes more than what is currently formalized.
- Current scope: the enumerative side of the paper (§3–§4 + §5.3
  numerical) plus the 10 subgroup classes of the Burnside ring (§5.1–5.2,
  first milestone). The algebraic side (§5.1–5.2 table of marks, §5.4
  USCI-CF) is **not yet formalized**.
- `.github/workflows/` files exist from initial commit but never run
  (no remote). They are speculative.

## What is currently closed

| Paper result | File | Status |
|---|---|---|
| §3, Def. 3.2 (G = S₃ × ℤ/2, \|G\| = 12) | `GroupAction.lean`, `Instances/JAM/Instances.lean` | ✅ |
| §3, Lemma 3.2 (G ≅ S₃ × ℤ/2) | `GroupAction.lean` (`card_G`) | ✅ |
| §4, Lemma 4.2 (~ is equivalence) | `Equivalence.lean` | ✅ |
| §4, Thm 3.9 (κ uniqueness) | `Canonical.lean` (`κ_eq_iff`) | ✅ |
| §4, Thm 3.10 (column multisets) | `ColumnMultisets.lean` (`jamEquiv_iff_cols`) | ✅ |
| §4, Thm 3.11 (κ optimal, structural) | `KappaOptimal.lean` (`κ_eq_min_κS3`) | ✅ |
| `List.Perm → Equiv.Perm (Fin 3)` bridge | `ListPermEquiv.lean` (original contribution) | ✅ |
| §5.3, Thm 5.7 (PL closed form, n = 2..8) | `Instances/JAM/ClosedForms.lean` (`numOrbitsPL`) | ✅ **numerical only** |
| §5.3, Thm 5.7 (BPL/BU/BBU closed forms, n ≤ 7) | `Burnside/Enumeration.lean` | ✅ **numerical only** |
| §5.3, `tab:fixed` (marks of 6 element classes) | `Burnside/Marks.lean` | ✅ **numerical only** |
| §5.3, 6 conjugacy classes of **elements** of G | `Burnside/ElementClasses.lean` | ✅ |
| §5.1–5.2, 10 conjugacy classes of **subgroups** of G | `Burnside/SubgroupClasses.lean` | ✅ |

## What is **not** yet formalized (the real work)

### A. Algebraic Burnside

**Reduced (2026-11-30):** `Framework/FixedPoints.lean` proves, for every
columnar spec, `|X/G|·|G| = Σ_g ∏_{cycles O of t} #{w ∈ R | g^|O| • w = w}`
(`burnside_cycles`). What remains for Thm 5.7 is instance data: the cycle
type of `Fin.revPerm` on `Fin n` and the row fixed-point counts per class.

Current `Burnside/Enumeration.lean` verifies `burnsideSum* n =
closedFormNum* n` **numerically for n = 2..7 or 2..8**. That is
`native_decide` on `Nat`, not a proof.

- [x] Theorem 5.7 for **all n ≥ 2**, the four binary options:
      `Instances/JAM/Enumeration.lean` (`card_orbits_PL/BPL/BU/BBU`),
      stated on the number of orbits itself (`|X_n/G|·12 = closedFormNum* n`).
- [x] Same for BPL, BU, BBU.
- [ ] Algebraic version of `tab:fixed`: prove `|Fix(g)| = ...` for
      arbitrary `n`, not just `n = 2, 3`.
- [ ] Combine: derive `Thm 5.7` algebraically from `tab:fixed` +
      Burnside's lemma, without `native_decide`.

### B. BPL/BU dichotomy (paper §5, Prop 5.10)

`BPLBU.lean` is a placeholder. The paper states:

> For k ≥ 2, `X_k^BPL` and `X_k^BU` are isomorphic as G-sets iff k is
> even.

- [ ] Formalize the `k = 2` case (marks of `X_2^BPL` and `X_2^BU`
      coincide, table `tab:marks-k2`).
- [ ] Lift to `k = 2m` via block decomposition.
- [ ] Odd case: `|Fix(v)|` differs (use `tab:fixed`).
- [ ] Requires the marks argument (`Lemma 4.5`).

### C. Extended options 5–8 (paper §6)

`Instances/JAM/ValidRows.lean` covers options 1–4 (PL, BPL, BU, BBU)
only. Options 5–8 use the extended alphabet (`*x`, `(+x-y)`).

- [ ] Extend `Token` with `fixed` and `pair` (already in `Basic.lean`,
      but `ValidRows` only uses options 1–4).
- [ ] Define `validRows5`, `validRows6`, `validRows7`, `validRows8`.
- [ ] State and prove the fixed-point counts for options 5–8.
- [ ] Confirm `burnsideSum* = closedFormNum*` for options 5–8.

### D. The canonical filtering algorithm (paper §7)

`Algorithm.lean` is a placeholder.

- [ ] Define `filterCanonical : List (Chain A r k) → List (Chain A r k)`
      (or `Finset` variant) using `κComputable`.
- [ ] Correctness theorem:
      - Completeness: every equivalence class in the input is
        represented.
      - Non-redundancy: no two distinct representatives are equivalent.
- [ ] The paper's cost claim (`O(m · |K| · k)`) is not formalizable
      without a cost model; do correctness only.

### E. USCI-CF and chiral/achiral split (paper §5.4)

- [ ] Define the sign map `ε : G → {±1}` and the sign-twisted
      Burnside formula (Theorem 5.9 in the paper).
- [ ] Formalize the homospheric / enantiospheric classification of the
      10 subgroup classes (paper, `rem:usci-cf`).
- [ ] (Optional) Compute USCI-CF for `X_k` for the four binary options.
      Depends on **A** and **F**.

### F. Burnside ring and table of marks (paper §5.1–5.2)

- [x] Rename `Burnside/SubgroupClasses.lean` → `Burnside/ElementClasses.lean`.
- [x] New `Burnside/SubgroupClasses.lean`: the 10 conjugacy classes of
      **subgroups** of `G` (paper `tab:subgroups`). See
      [ADR-0014](../adr/0014-subgroup-classes-burnside-ring.md).
- [x] Compute the 10×10 table of marks (`paper App. tab:marks`):
      `Burnside/MarksTable.lean`, `marksTable_eq_expected`
      (`native_decide`).
- [ ] Formalize `Lemma 4.5` (classification of finite G-sets by marks).
- [ ] Prerequisite for **B** and **E**.

### H. General site group `P ≤ S_r` (ADR-0015, proposed)

Make JAM one instance of a general framework in which `P` is any group
acting on the sites (square cells: `D₄ ≤ S₄`; rectangular: `V₄ ≤ S₄`).
See [ADR-0015](adr/0015-columnar-spec-general-site-group.md) for the
design and the step-by-step migration plan. Supersedes the target of
**G** below.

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
- [ ] C, D.
- [ ] Square cell: pending confirmation of the "double buckling"; may
      require generalizing `ColumnarSpec` to one group `G` with three
      homomorphisms (sites, layers, atoms).

### G. Migration and cleanup

- [ ] Migrate legacy root files to `Core/` / `Orbits/` / `Instances/JAM/`
      (ADR-0012). Unifies the two `Chain` types
      (`Basic.Chain o Atom k` and `Core.Chain A r k`).
- [x] Align the two `κ` definitions: superseded by `Framework.κ` and
      `Framework.κList` with `κList_eq_κ` (ADR-0015).

## Technical debt (non-mathematical)

- [x] `docs/adr/README.md`: full index (13 accepted + 1 proposed).
- [x] ADR-0007: aligned with actual implementation.
- [x] ADR-0009: renamed to `element-classes-explicit`, corrected
      citation and title (was incorrectly citing `lem:subgroups` for the
      6 element classes; now cites `tab:fixed`).
- [x] `Basic.lean`: `Token.sign` docstring added.
- [x] Removed `gitlog.txt`.
- [x] Warning migration in `Core/Order.lean`: `if_pos` → `ite_eq_left`,
      `if_neg` → `ite_eq_right` (migrated in a separate commit).
- [x] `Theory/Alphabets/` removed: the theory of alphabets lives in
      `ColumnarGSets/Alphabets/` (§I).

## When (and only when) the formalization above is complete

- [ ] Paper: rewrite to match the formalization scope, or extend the
      formalization to match the paper. Decide when complete.
- [ ] Resolve `canonJAM` vs `ColumnarGSets`: different artifacts.
- [ ] Zenodo DOI (direct upload, no GitHub required).
- [ ] GitHub repo (activates the speculative `.github/workflows/`).
- [ ] Mathlib PR for the multiset/permutation bridge
      (`Framework/Bridge.lean`, generalizing `ListPermEquiv`).
- [ ] Theory of alphabets (Theorems A–D): in progress, see §I.

## Known regressions / gotchas

- **`Diagnose.lean`**: must NOT be imported. Contains `#eval` that runs
  at check time. Keep as leaf.
- **`native_decide` fragility**: no new `example` in docstrings
  (ADR-0006). Cross-module instances require `public meta import` (see
  `Burnside/SubgroupClasses.lean`, ADR-0014).
- **`Burnside/ElementClasses.lean`**: was named `SubgroupClasses.lean`
  until 2026-11-15 (ADR-0009 Changelog). Implements the 6 **element**
  classes; the 10 **subgroup** classes are in the new
  `Burnside/SubgroupClasses.lean` (ADR-0014).
- **Zero-warnings claim**: not verified from a clean build. Verify with
  `lake clean && lake build ColumnarGSets columnar_gsets_main` before
  publishing anything.
- **`.github/workflows/`**: speculative — have never executed.

## Verification (before each commit)

```bash
lake build ColumnarGSets columnar_gsets_main
grep -rn "sorry" ColumnarGSets/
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
