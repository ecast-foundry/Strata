# ROADMAP — ColumnarGSets

Living document. Last updated: 2026-11-15.

## Context

- Solo project, no collaborators.
- No GitHub repo yet (local-only `.git`).
- `.github/workflows/` files exist from initial commit but never run
  (no remote). They activate when the repo is pushed.
- Goal of this phase: **paper validation artifact**, citable via Zenodo.
- Goal of the next phase (post-paper): abstract theory of columnar
  alphabets, then GitHub + Mathlib PRs.

## Three artifacts (unchanged, still valid)

| Artifact | Destination | Timeline |
|---|---|---|
| This repo | Zenodo DOI, cited from MATCH | **Now** |
| `ListPermEquiv.lean` + `Core/` general | Mathlib PR | After paper |
| `Theory/Alphabets/` | Post-theory (G-sets) | After paper |

## Immediate priorities (paper → Zenodo)

### 1. Close Phase 4 (docstrings)

Done (commits in `main`):

- `de43295` ListPermEquiv P0
- `48365dd` ColumnMultisets / Canonical / KappaOptimal P0
- `ca77221` Computable / GroupAction P0
- `8c0454f` Instances / ValidRows / ClosedForms P0

Pending (not blocking the paper, but good for "clean finish"):

- [ ] **chore commit** (still uncommitted from previous session):
  - `.gitignore` extended
  - `Algorithm.lean`, `BPLBU.lean` module docstrings
  - `Diagnose.lean` fix (`#eval` docstring)
  - `Theory/Alphabets/.gitkeep`, `Test/.gitkeep`
  - `rm diff.txt`
- [ ] `docs/adr/README.md`: index still lists only 3 of 13 ADRs
- [ ] ADR-0007: align with implementation (`loc`/`mk` are `have`)
- [ ] ADR-0001: appears truncated (missing Consequences/References)
- [ ] `Core/Order.lean`: **16 docstrings reverted**, re-apply
      **block-by-block** with `lake build` between. Do NOT touch proofs
      (previous attempt regressed `ite_eq_left` → `if_pos` and broke
      lines 239/255).

### 2. Package for Zenodo (can be done without GitHub)

Zenodo accepts a direct upload — no GitHub required. Path:

- [ ] `lake build ColumnarGSets columnar_gsets_main` (6305 jobs)
- [ ] `grep -rn sorry ColumnarGSets/` (empty)
- [ ] `CITATION.cff`:
  - ORCID `0009-0006-4268-3323`
  - Honest scope: *"Formalization of Theorems 3.9, 3.10, 3.11 and
    numerical verification of Theorem 5.7 (PL) for n ≤ 8"*
  - **NOT** "full formalization of the paper" (see §Gap below)
- [ ] `CHANGELOG.md` (v0.1.0)
- [ ] `.zenodo.json` (optional but recommended for metadata control)
- [ ] `README.md`: add "How to cite" section
- [ ] Create `columnar-gsets-v0.1.0.zip` (git archive)
- [ ] Upload to Zenodo → get DOI
- [ ] Add DOI badge to `README.md` + `CITATION.cff`

### 3. Paper edit (before submission)

- [ ] Resolve `canonJAM` vs `ColumnarGSets`: they are different artifacts
      (`canonJAM` is the Python reference implementation; `ColumnarGSets`
      is the Lean formalization). Either the paper cites both, or the
      README clarifies the relationship.
- [ ] Abstract currently says *"implemented in the open-source canonJAM
      package"* — if the paper is not yet submitted, add a line for the
      Lean artifact + DOI. If already submitted, the Zenodo README
      handles it.

## Deferred (activate when ready)

### When the repo goes to GitHub

- [ ] Push to GitHub
- [ ] Verify `.github/workflows/lean_action_ci.yml` runs (it exists but
      has never run — no remote)
- [ ] Verify `.github/workflows/update.yml` runs (lake update automation)
- [ ] `.github/workflows/create-release.yml`: check Zenodo compatibility
      if you switch to GitHub-Zenodo integration
- [ ] If/when collaborators join: `CONTRIBUTING.md`, `STYLE.md`,
      `.github/ISSUE_TEMPLATE/*`, `.github/PULL_REQUEST_TEMPLATE.md`
- [ ] `docs.yml` for doc-gen4 (requires GitHub Pages)

### When the abstract theory (G-sets / alphabets) is ready

- [ ] `Theory/Alphabets/`: formalize Theorems A–D
  - A: factorization `X/(P×K) ≅ (X/P)/K`
  - B: multiset collapse `X/S_r ≅ ValidMultisets` (needs `P = S_r`)
  - C: canonical form via `κ_K` + sort
  - D: alphabet equivalence `X_k ≅_G X'_k`
- [ ] Generalize `ListPermEquiv` from `Fin 3` to `Fin n`
- [ ] Separate repo for Mathlib-ready modules (`Core/`, `ListPermEquiv`)

### Mathlib PRs (after paper)

- [ ] PR #1: `List.Perm.equiv` for `Fin 3` (from `ListPermEquiv.lean`,
      strip ADR references)
- [ ] PR #2 (if worthwhile): `chainLexLe` general lex order

## Known regressions / gotchas

- **`Core/Order.lean`**: 16 docstrings reverted (previous attempt broke
  proofs at lines 239, 255). Re-apply docstrings only.
- **`Diagnose.lean`**: must NOT be imported. Contains `#eval` that
  executes at check time. Keep as leaf.
- **`native_decide` fragility**: no new `example` in docstrings (ADR-0006).
- **`Burnside/SubgroupClasses.lean`**: misleading name. Implements the 6
  **element** conjugacy classes (for Burnside's lemma), NOT the 10
  **subgroup** conjugacy classes of the Burnside ring. Rename post-paper.
- **Zero-warnings claim**: not verified from clean build. Verify with
  `lake clean && lake build ColumnarGSets columnar_gsets_main` before
  Zenodo.
- **`.github/workflows/`**: speculative — have never executed.

## Paper ↔ Lean gap (for honest Zenodo metadata)

The paper §5 has more theory than the Lean formalization:

| Paper § | Lean status |
|---|---|
| §3 (definitions, group G) | ✅ complete |
| §4.4 Thm 3.10 (column multisets) | ✅ complete |
| §4.5 Thm 3.9 (κ uniqueness) | ✅ complete |
| §4.6 Thm 3.11 (κ optimal, structural) | ✅ complete |
| §4.8 Prop 5.10 (BPL/BU dichotomy) | ❌ `BPLBU.lean` is placeholder |
| §5.1–5.2 (Burnside ring, 10×10 table of marks) | ❌ not formalized |
| §5.3 Thm 5.7 (closed forms) | ⚠️ **numerical** for n = 2..8, not algebraic |
| §5.4 (USCI-CF, chiral split) | ❌ not formalized |
| §6 (extended options 5–8) | ❌ `ValidRows.lean` covers options 1–4 only |
| §7 (algorithm) | ❌ `Algorithm.lean` is placeholder |

`CITATION.cff` scope must match this table, not the paper's abstract.

## Verification (before each commit)

```bash
lake build ColumnarGSets columnar_gsets_main    # must say "successfully"
grep -rn "sorry" ColumnarGSets/                  # must be empty
git status --short                                # check what's staged
```

For a full reproducibility check (before Zenodo):

```bash
lake clean && lake build ColumnarGSets columnar_gsets_main
grep -rn sorry ColumnarGSets/
```

## Commit log (recent)

```
8c0454f docs(instances/jam): add P0 docstrings for computability layer
ca77221 docs(core): add P0 docstrings for kappaComputable and card_G
48365dd docs(legacy): add P0 docstrings for Theorems 3.9, 3.10, 3.11
de43295 docs(list-perm-equiv): add P0 docstrings for the bridge lemma
1bb720b docs(core/action): add declaration docstrings
df77b465 docs(legacy): add module docstrings for the 9 legacy files
...
```
