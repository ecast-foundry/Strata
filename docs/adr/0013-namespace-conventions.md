# ADR 0013: Namespace conventions

## Status
Accepted

## Context

The formalization has 5 layers of code (`Core/`, `Orbits/`, `Canonical/`,
`Instances/JAM/`, `Burnside/`) plus legacy files in the root. Each layer
needs a namespace that reflects its role.

**The question**: what namespaces to use.

**Alternatives considered**:

1. **Single `ColumnarGSets` namespace.** Rejected: all names in one
   namespace, with no layer separation. Makes it hard to know which
   theorem belongs to which layer.
2. **Namespaces per file.** Rejected: too granular; `Core.Chain`,
   `Core.Action`, `Core.Order` would be three namespaces for the same
   conceptual layer.
3. **Namespaces per layer.** Accepted.

## Decision

Use **one namespace per layer**:

| Layer | Namespace |
|---|---|
| `Framework/` | `ColumnarGSets.Framework` (ADR-0015) |
| `Core/` | `ColumnarGSets.Core` |
| `Orbits/` | `ColumnarGSets.Orbits` |
| `Canonical/` | `ColumnarGSets.Canonical` |
| `Instances/JAM/` | `ColumnarGSets.Instances.JAM` |
| `Burnside/` | `ColumnarGSets.Burnside` |
| Legacy (root) | `ColumnarGSets` |

The legacy files use the root namespace `ColumnarGSets`. New files use
the layer namespaces. This is temporary (see ADR-0012 for the migration
plan).

Inside each namespace, definitions and lemmas are not further grouped by
sub-namespace (except for the legacy files, which use namespaces like
`ColumnarGSets.Chain`).

## Consequences

### Positive

- **Clear layer separation**: a reader can tell from the namespace alone
  which layer a theorem belongs to.
- **Efficient imports**: `Core/` does not import `Instances/JAM/` or
  `Burnside/`, so the dependency graph is acyclic and the build is
  parallelizable.
- **Predictable naming**: `ColumnarGSets.Core.chainLexLe`,
  `ColumnarGSets.Canonical.κ`, etc.

### Negative

- **Verbose names**: `ColumnarGSets.Core.chainLexLe` is long. Mitigated by
  `open ColumnarGSets.Core` at the top of files that use it.
- **Legacy files use the root namespace**, which is inconsistent with the
  new layers. This is documented and will be fixed by ADR-0012's migration.

### Neutral

- **Documentation references**: in docstrings and ADRs, we refer to
  declarations by their short name (e.g., `chainLexLe`) and mention the
  namespace only when there is ambiguity.

## References

- `ColumnarGSets/Core/`, `Orbits/`, `Canonical/`, `Instances/JAM/`,
  `Burnside/` (layer namespaces).
- `ColumnarGSets/` (root, legacy namespace).
- Related: [ADR-0012](0012-legacy-migration-pending.md).

## Changelog

- 2026-11-30: added the `Framework/` layer (`ColumnarGSets.Framework`),
  introduced by ADR-0015.
