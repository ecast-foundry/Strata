# Architecture Decision Records

This directory contains the Architecture Decision Records (ADRs) for the
Columnar G-Sets formalization. Each ADR documents a non-trivial design
decision, following the format proposed by Michael Nygard (2011).

## Convention

- **File name**: `NNNN-short-title.md`, where `NNNN` is a zero-padded
  sequential number.
- **Status field**: one of `Proposed`, `Accepted`, `Deprecated`,
  `Superseded by ADR-NNNN`.
- **Immutability**: accepted ADRs are not edited. If a decision changes,
  a new ADR supersedes the old one, and the old one's status is updated
  to `Superseded by ADR-NNNN`.

## Index

| ID | Title | Status |
|---|---|---|
| [0001](0001-use-bool-for-jamk.md) | Use `Bool` instead of `Multiplicative (ZMod 2)` for JAMK | Accepted |
| [0003](0003-chain-lexicographic-order.md) | Chain lexicographic order via `piLexLe` composition | Accepted |
| [0007](0007-list-perm-equiv-contribution.md) | `ListPermEquiv` (original contribution) | Accepted |

_Pending: 0002, 0004, 0005, 0006, 0008, 0009, 0010, 0011, 0012, 0013._

## Template

See [`template.md`](template.md) for the format of new ADRs.
