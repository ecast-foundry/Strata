# Architecture Decision Records

This directory contains the Architecture Decision Records (ADRs) for the
Strata formalization. Each ADR documents a non-trivial design
decision, following the format proposed by Michael Nygard (2011).

## Convention

- **File name**: `NNNN-short-title.md`, where `NNNN` is a zero-padded
  sequential number.
- **Status field**: one of `Proposed`, `Accepted`, `Deprecated`,
  `Superseded by ADR-NNNN`.
- **Immutability of decisions**: accepted ADRs are not edited to change
  the *decision*. If a decision changes, a new ADR supersedes the old one,
  and the old one's status is updated to `Superseded by ADR-NNNN`.
- **Corrections allowed**: factual errors (wrong titles, wrong citations,
  wrong file paths, typos) are corrected in place, with a `## Changelog`
  entry at the end of the ADR documenting the change.

## Index

| ID | Title | Status |
|---|---|---|
| [0001](0001-use-bool-for-jamk.md) | Use `Bool` instead of `Multiplicative (ZMod 2)` for JAMK | Superseded by ADR-0021 |
| [0002](0002-planar-buckled-distinction.md) | Planar/Buckled distinction via `OptionType` | Accepted |
| [0003](0003-chain-lexicographic-order.md) | Chain lexicographic order via `piLexLe` composition | Accepted |
| [0004](0004-kappa-computable.md) | Computable `kappa` with `foldr` over explicit list | Superseded by ADR-0021 |
| [0005](0005-support-interpreter.md) | `lean_exe` with `supportInterpreter := true` | Superseded (2026-12-01) |
| [0006](0006-local-abbrev-for-native-decide.md) | Local `abbrev` for `native_decide` cross-module access | Accepted |
| [0007](0007-list-perm-equiv-contribution.md) | `ListPermEquiv` (original contribution) | Accepted |
| [0008](0008-chain-to-nat-list.md) | `chainToNatList` for `native_decide` | Accepted |
| [0009](0009-element-classes-explicit.md) | Explicit **element** conjugacy classes as `Finset` literals | Accepted |
| [0010](0010-marks-tab-fixed.md) | Fixed-Point Table verified numerically | Accepted |
| [0011](0011-burnside-numerical-vs-algebraic.md) | Burnside numerical vs algebraic | Accepted |
| [0012](0012-legacy-migration-pending.md) | Legacy files migration pending | Accepted, implemented 2026-12-01 |
| [0013](0013-namespace-conventions.md) | Namespace conventions | Accepted |
| [0014](0014-subgroup-classes-burnside-ring.md) | The 10 **subgroup** conjugacy classes (Burnside ring) | Accepted (implemented) |
| [0015](0015-columnar-spec-general-site-group.md) | `ColumnarSpec`: a general site group `P` (with `S_r` as a special case) | Accepted (implemented 2026-12-01) |
| [0016](0016-one-group-three-homomorphisms.md) | `ColumnarSpec` with one group `G` and three homomorphisms; the product case becomes `ProductSpec` | Accepted (phases 1–5 implemented 2026-12-02; phase 4 in ADR-0017) |
| [0017](0017-scaffold-group-restriction-slots.md) | The scaffold group, restriction to subgroups, and slot models acted on by one group | Accepted (§1–3 implemented 2026-12-02, with twists; closes ADR-0016 phase 4; §4 in ADR-0018) |
| [0018](0018-polya-de-bruijn-bridge.md) | The bridge to Pólya–de Bruijn: a columnar `G`-set is a power action | Accepted (phases 1–4 implemented 2026-12-02) |
| [0019](0019-adjacency-constraints-transfer-matrices.md) | Constraints between adjacent layers: transfer matrices | Accepted (phases 1–2 and geometric phase 3 implemented 2026-12-02) |
| [0020](0020-unified-terminology-laminar-blueprint.md) | One vocabulary for the article, Strata, canonJAM and Laminar; the Laminar blueprint | Accepted (2026-12-03) |
| [0021](0021-retire-instance-layer-shared-tokens.md) | Retire the instance-based layer; one shared token alphabet | Accepted (2026-12-16) |
| [0022](0022-one-counting-api.md) | One counting API, for any flip spec | Accepted (2026-12-16) |
| [0023](0023-options-by-base-row.md) | An option is given by its base row | Accepted (2026-12-16) |

## Template

See [`template.md`](template.md) for the format of new ADRs.
