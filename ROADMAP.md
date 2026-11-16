# ROADMAP — ColumnarGSets

Living document. Last updated: 2026-11-15.

## Context

- Solo project, no collaborators, no remote.
- The formalization is **in progress**, not finished. The paper
  (`CG-Sets.tex`) describes more than what is currently formalized.
- Current scope of the formalization: the enumerative side of the paper
  (§3–§4 + §5.3 numerical). The algebraic side (§5.1–5.2 Burnside ring,
  §5.4 USCI-CF) is **not yet formalized**.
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
| §5.3, 6 conjugacy classes of G (elements) | `Burnside/SubgroupClasses.lean` | ✅ |

## What is **not** yet formalized (the real work)

These are the gaps between the paper and the Lean code. They are not
"debt" — they are the actual mathematical content that still needs
doing.

### A. Algebraic Burnside (the big one)

The current `Burnside/Enumeration.lean` verifies `burnsideSum* n =
closedFormNum* n` **numerically for n = 2..7 or 2..8**. That is
`native_decide` on `Nat`, not a proof.

- [ ] Algebraic proof of `burnsideSumPL n = closedFormNumPL n` for
      **arbitrary n** (parity split, induction, combinatorial identity).
- [ ] Same for BPL, BU, BBU.
- [ ] Algebraic version of `tab:fixed`: prove `|Fix(g)| = ...` for
      arbitrary `n`, not just `n = 2, 3`.
      - PL: `v ↦ 3^⌈n/2⌉`, `τv ↦ 3^⌈(n-1)/2⌉`, etc.
      - BPL/BU/BBU: parity-dependent formulas.
- [ ] Combine: derive `Thm 5.7` algebraically from `tab:fixed` +
      Burnside's lemma, without `native_decide`.

This is what the user called "tratamiento de enumeración, no
algebraico". It is the largest pending chunk.

### B. BPL/BU dichotomy (paper §5, Prop 5.10)

`BPLBU.lean` is a placeholder. The paper states:

> For k ≥ 2, `X_k^BPL` and `X_k^BU` are isomorphic as G-sets iff k is
> even.

- [ ] Formalize the `k = 2` case (marks of `X_2^BPL` and `X_2^BU`
      coincide, table `tab:marks-k2`).
- [ ] Lift to `k = 2m` via block decomposition.
- [ ] Odd case: `|Fix(v)|` differs (use `tab:fixed`).
- [ ] This requires the marks argument (`Lemma 4.5` in the paper).

### C. Extended options 5–8 (paper §6)

`Instances/JAM/ValidRows.lean` covers options 1–4 (PL, BPL, BU, BBU)
only. Options 5–8 use the extended alphabet (`*x`, `(+x-y)`).

- [ ] Extend `Token` with `fixed` and `pair` (already in `Basic.lean`,
      but `ValidRows` only uses options 1–4).
- [ ] Define `validRows5`, `validRows6`, `validRows7`, `validRows8`.
- [ ] State and prove the fixed-point counts for options 5–8
      (paper §6, `rem:option-5`).
- [ ] Confirm `burnsideSum* = closedFormNum*` for options 5–8.

### D. The canonical filtering algorithm (paper §7)

`Algorithm.lean` is a placeholder.

- [ ] Define `filterCanonical : List (Chain A r k) → List (Chain A r k)`
      (or `Finset` variant) using `κComputable`.
- [ ] State the correctness theorem:
      - Completeness: every equivalence class in the input is
        represented.
      - Non-redundancy: no two distinct representatives are equivalent.
- [ ] The paper's cost claim (`O(m · |K| · k)`) is not formalizable in
      Lean without a cost model; do correctness only.

### E. USCI-CF and chiral/achiral split (paper §5.4)

- [ ] Define the sign map `ε : G → {±1}` and the sign-twisted
      Burnside formula (Theorem 5.9 in the paper).
- [ ] Formalize the homospheric / enantiospheric classification of the
      10 subgroup classes (paper, `rem:usci-cf`).
- [ ] (Optional) Compute USCI-CF for `X_k` for the four binary options.
      This depends on **A** and the Burnside ring formalism below.

### F. Burnside ring and table of marks (paper §5.1–5.2)

The paper uses the Burnside ring Ω(G) and the **10×10 table of marks**
of `S₃ × ℤ/2`. The Lean code only has the 6 **element** classes,
not the 10 **subgroup** classes.

- [ ] Rename `Burnside/SubgroupClasses.lean` → `Burnside/ElementClasses.lean`
      (it implements element classes, not subgroup classes).
- [ ] New `Burnside/SubgroupClasses.lean`: the 10 conjugacy classes of
      subgroups of `G` (paper `tab:subgroups`).
- [ ] Compute the 10×10 table of marks (`paper App. tab:marks`).
- [ ] Formalize `Lemma 4.5` (classification of finite G-sets by marks).
- [ ] This is a prerequisite for **B** and **E**.

### G. Migration and cleanup (paper §3, §7, App. A)

- [ ] Migrate legacy root files to `Core/` / `Orbits/` / `Instances/JAM/`
      (ADR-0012). This unifies the two `Chain` types
      (`Basic.Chain o Atom k` and `Core.Chain A r k`).
- [ ] Align the two `κ` definitions (`Canonical.κ` via `Finset.min'`,
      and `Canonical/Computable.κComputable`).
- [ ] Re-apply the 16 `Core/Order.lean` docstrings that were reverted
      (see "Known regressions" below).

## Deuda técnica menor (no matemática)

- [ ] Commit the chore that was staged but never committed:
      `.gitignore`, `Algorithm.lean`, `BPLBU.lean` docstrings,
      `Diagnose.lean` fix, `.gitkeep` files, `rm diff.txt`.
- [ ] `docs/adr/README.md`: index lists only 3 of 13 ADRs.
- [ ] ADR-0007: align with implementation (`loc`/`mk` are `have`).
- [ ] ADR-0001: appears truncated (missing Consequences/References).
- [ ] `Core/Order.lean`: 16 docstrings reverted. Re-apply
      **block-by-block**, do not touch proofs (a previous attempt broke
      lines 239 and 255).
- [ ] `Basic.lean`: `Token.sign` docstring (1 line).
- [ ] Check P0 coverage of `Orbits/` and `Burnside/` (not yet done).

## When (and only when) the formalization above is complete

The user's stated goal: the repo becomes a **validation artifact** for
the paper. This is **not** the current focus. It is the *next* focus,
after the formalization is done.

- [ ] Paper: rewrite to match the formalization scope, or extend the
      formalization to match the paper. Decide when complete.
- [ ] Resolve `canonJAM` vs `ColumnarGSets`: they are different
      artifacts.
- [ ] Zenodo DOI (Zenodo accepts direct upload, no GitHub required).
- [ ] GitHub repo (activates the speculative `.github/workflows/`).
- [ ] Mathlib PR for `List.Perm.equiv` (strip ADR references).
- [ ] `Theory/Alphabets/`: abstract theory of columnar alphabets
      (Theorems A–D), post-paper.

## Known regressions / gotchas

- **`Core/Order.lean`**: 16 docstrings reverted (previous attempt
  regressed `ite_eq_left` → `if_pos` and broke proofs at lines 239, 255).
  Re-apply docstrings only, never proof terms.
- **`Diagnose.lean`**: must NOT be imported. Contains `#eval` that runs
  at check time. Keep as leaf.
- **`native_decide` fragility**: no new `example` in docstrings
  (ADR-0006).
- **`Burnside/SubgroupClasses.lean`**: misleading name (element classes,
  not subgroup classes). See item **F**.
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
8c0454f docs(instances/jam): add P0 docstrings for computability layer
ca77221 docs(core): add P0 docstrings for kappaComputable and card_G
48365dd docs(legacy): add P0 docstrings for Theorems 3.9, 3.10, 3.11
de43295 docs(list-perm-equiv): add P0 docstrings for the bridge lemma
1bb720b docs(core/action): add declaration docstrings
df77b465 docs(legacy): add module docstrings for the 9 legacy files
...
```
