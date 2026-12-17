# ADR 0012: Legacy files migration pending

## Status
Accepted; **implemented 2026-12-01** (see "Outcome" below)

## Context

The repository has two layers of files:

1. **General** (`Core/`, `Orbits/`, `Canonical/`): `Chain A r n` with
   `A`, `r`, `n` free; `MulAction (P × K)` with `P`, `K` free; no
   `OptionType`; no JAM-specific types.

2. **JAM-specific** (`Instances/JAM/`, `Burnside/`): concrete instances
   with `P = S₃`, `K = Bool`, `A = Token Unit` or `Token (Fin 2)`,
   `r = 3`.

3. **Legacy** (root of `Strata/`): `Basic.lean`, `GroupAction.lean`,
   `Equivalence.lean`, `Canonical.lean`, `ColumnMultisets.lean`,
   `KappaOptimal.lean`, `Valid.lean`, `Burnside.lean`, `ListPermEquiv.lean`.

The legacy files were the original implementation (before the refactor).
They are now **duplicated** by the general + JAM-specific layers:
`Basic.lean` duplicates `Core/Chain.lean`, `GroupAction.lean` duplicates
`Core/Action.lean`, etc.

**The problem**: the legacy files are still in the root, and they are
still imported by `Strata.lean`. This creates confusion: which
`Chain` should a reader use?

**Alternatives considered**:

1. **Delete the legacy files immediately.** Rejected: they are still used
   by `ListPermEquiv.lean` (which is a contribution, and has not been
   migrated yet), and by some tests.
2. **Migrate everything to the new layers at once.** Rejected: it is a
   large refactor, with risk of breaking the build.
3. **Keep both, with a documented migration plan.** Accepted.

## Decision

Keep the legacy files in the root, **with the following plan**:

1. **`ListPermEquiv.lean`** stays in the root for now, because it is
   used by both `ColumnMultisets.lean` (legacy) and the general layer.
   It will be moved to `Instances/JAM/` when the legacy files are
   migrated.

2. **The other legacy files** (`Basic`, `GroupAction`, `Equivalence`,
   `Canonical`, `ColumnMultisets`, `KappaOptimal`, `Valid`, `Burnside`)
   are still imported, but their content is duplicated in `Core/`,
   `Orbits/`, `Canonical/`, `Instances/JAM/`, `Burnside/`.

3. **Migration is planned** for a future session: after the ADRs, docstrings,
   and CI are in place, the legacy files will be deprecated (with
   `@[deprecated]` annotations) and eventually removed.

## Consequences

### Positive

- No risk of breaking the build: the legacy files are still functional.
- The general layer and the JAM layer can evolve independently.
- Readers can see both the "old" and "new" implementations side by side,
  which helps understand the refactor.

### Negative

- **Confusion**: a reader might not know which `Chain` to use (`Basic.Chain`
  vs `Core.Chain`).
- **Code duplication**: the same concepts are formalized twice.
- **Imports**: `Strata.lean` imports both the legacy files and the
  new layers, which increases build time and makes the dependency graph
  harder to follow.

### Neutral

- The migration is mechanical: for each legacy file, identify which
  content goes to `Core/` (general) and which to `Instances/JAM/` (JAM),
  and move accordingly.
- `ListPermEquiv.lean` is the last to migrate, because it is used by both
  layers.

## References

- `Strata/` (root, legacy files).
- `Strata/Core/`, `Orbits/`, `Canonical/`, `Instances/JAM/`,
  `Burnside/` (new layers).
- Related: [ADR-0013](0013-namespace-conventions.md).

## Outcome (2026-12-01)

The legacy layer was removed rather than deprecated (a single-author
repository with no downstream users; everything stays in the git history
and the backup branches):

- Removed: `Basic`, `GroupAction`, `Equivalence`, `Canonical`,
  `ColumnMultisets`, `KappaOptimal`, `Valid`, `Burnside`, and the
  placeholders `Algorithm`, `BPLBU`.
- Kept: the token alphabet of `Basic.lean` (`Token`, `OptionType`,
  `Token.sign`), now `Instances/JAM/Tokens.lean`, still in the root
  namespace `Strata` to avoid renaming every use.
- Moved: `ListPermEquiv.lean` to `Framework/ListPermEquiv.lean`
  (namespace `Strata.Framework`), as a standalone result,
  generalized by `Framework/Bridge.lean`.
- Rewritten: `Instances/JAM/Spec.lean` (no `toLegacy` bridge),
  `Instances/JAM/Canonical.lean` (`JamEquiv` defined on `jamSpec` chains),
  `Instances/JAM/Columns.lean`, `Instances/JAM/ValidRows.lean` (legacy
  `ValidChain*`/`X*` removed), `Burnside/ElementClasses.lean`,
  `Burnside/Marks.lean` (no legacy import).

## Changelog

- 2026-12-16: the instance-based layer (`Core/Action`, `Orbits/`, `Canonical/`, `JAM/Instances`) was retired too, and `Tokens.lean` moved to `Alphabets/` (ADR-0021).
