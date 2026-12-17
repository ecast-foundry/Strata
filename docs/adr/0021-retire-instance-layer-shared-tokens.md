# ADR 0021: Retire the instance-based layer; one shared token alphabet

## Status
Accepted (2026-12-16). Supersedes ADR-0001 and ADR-0004.

## Context

A survey of the dependencies between declarations (not only between files)
found three knots:

1. **A layer nobody used.** `Core/Action.lean`, `Orbits/Columns.lean`,
   `Orbits/Equivalence.lean`, `Canonical/Computable.lean` and
   `Instances/JAM/Instances.lean` implemented the action with typeclass
   instances and `JAMK = Bool`. The framework (ADR-0015, ADR-0016) replaced
   them; only two guards of `Audit/Axioms.lean` still referred to them. The
   reason for `Bool` (ADR-0001) was `native_decide`, which the library no
   longer uses. The layer also declared global instances on core types
   (`Group Bool`, `MulAction Bool (Fin n)`).
2. **`Burnside/` and `Instances/JAM/` imported each other.** Only
   `Burnside/Marks.lean` (the Fixed-Point Table of the JAM options) needed
   JAM.
3. **The square and rectangular cells imported JAM** for the token alphabet
   alone (`Token`, `signPerm`), and their `Subgroups.lean` waited for
   `JAM/SubgroupClassification.lean` without using any of its results.

Alternatives:
- Keep the old layer as a computable version of `κ`. Rejected:
  `Framework.κList` is that version for every finite group action, with the
  same correctness theorem (`κList_eq_κ`).
- Apply `lake shake --fix`. Rejected: it removes the imports that
  `Audit/Axioms.lean` needs and adds about 1200 direct Mathlib imports.

## Decision

- Remove the five files of point 1. The audit guards `κList_eq_κ` instead.
- Move `Burnside/Marks.lean` to `Instances/JAM/Marks.lean`, namespace
  `Strata.Instances.JAM` (ADR-0013). `Burnside/` no longer imports JAM.
- Move `Instances/JAM/Tokens.lean` to `Alphabets/Tokens.lean`, with
  `signPerm` (from `JAM/Spec.lean`), in the root namespace `Strata` like
  `Token`.
- The square and rectangular cells import `Alphabets/Tokens.lean` and the
  framework, not JAM. Each file imports directly the Mathlib modules it
  used to receive through JAM.

Dependencies now go one way: `Core → Framework → Alphabets → Instances`,
with `Burnside → Instances/JAM`.

## Consequences

### Positive
- No cycle between folders, and no group structure on `Bool`.
- The square, rectangular and PbO cells build without waiting for JAM.

### Negative
- Renamed constants: `Strata.Burnside.card_fixed_*`, `tabFixed*`,
  `fixedProfile*`, `classRep` are now in `Strata.Instances.JAM`;
  `Strata.Instances.JAM.signPerm` is `Strata.signPerm`.

### Neutral
- `Framework/ListPermEquiv.lean` is also unused, and stays as a standalone
  result (ADR-0007).

## References

- `Strata/Alphabets/Tokens.lean`, `Strata/Instances/JAM/Marks.lean`,
  `Strata/Framework/Canonical.lean` (`κList_eq_κ`).
- Related: ADR-0001, ADR-0004 (superseded), ADR-0012, ADR-0013, ADR-0015.
