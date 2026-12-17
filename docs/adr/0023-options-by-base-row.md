# ADR 0023: An option is given by its base row

## Status
Accepted (2026-12-16)

## Context

Every option with one kind of layer is the orbit of one base row: the eight
JAM options, the square and rectangular options, the FeSe-type, Janus and
displaced layers. Each file wrote this by hand: the generated row system
with its coercions, the base row again as a second definition, one lemma
`fixRows_*_eq` per option, and the argument
`(fun _ => mem_generated_singleton)` in every profile. JAM had the same row
system under the name `singleRows`, and the two-kind module under `rowsOf`.

Alternatives:
- A `structure` with fields `spec`, `base`, `rows`, `profile`, …. Rejected:
  the rows are a function of the base row, so nothing is left to bundle, and
  the projections would hide the spec from instance search and from
  `decide +kernel`.
- A macro that declares an option with its theorems. Rejected: the profile
  and the closed form must be readable in the source.

## Decision

- `ColumnarSpec.rowsOf b` (`Framework/Spec.lean`) is the row system of an
  option with base row `b`; `mem_rowsOf` is its membership.
- Three lemmas pass from the option to a finite computation on the group:
  `card_rowsOf`, `fixRows_rowsOf`, `profile_rowsOf` (`Framework/Flip.lean`);
  `rowTripleOf_rowsOf` does it for the marks (`Alphabets/SubgroupMarks.lean`).
- Declaring an option takes two lines, its base row with a name and
  `rowsOf` of it. JAM's base rows have names too: `basePL`, `baseBPL`,
  `baseBU`, `baseBBU`, `baseOpt5`, …, `baseOpt8`.
- Options with the same profile share one proof of the closed form:
  `orbits_of_profileAdj`, `achiral_of_profileAdj` on the square, as
  `orbits_rectP`, `orbits_rectB` already did on the rectangle.

The general lemmas (`fixRows_eq_orbitFix`, `profile_eq_orbit`,
`rowTripleOf_eq_orbit`) stay, for a row system given in another way.

## Consequences

### Positive
- A new option is its base row, its profile (`profile_rowsOf` and
  `decide +kernel`) and its closed form.

### Negative
- In a `rw` or a `.trans`, `fixRows_rowsOf` needs the base row written out,
  `fixRows_rowsOf baseBPL _`: Lean does not find the spec from `_`.
- Renamed: `mem_generated_singleton` is `mem_rowsOf`,
  `card_generated_singleton` is `card_rowsOf`, `singleRows` is `rowsOf`,
  `mem_singleRows_iff_tokens` is `mem_rowsOf_iff_tokens`. Removed:
  `fixRows_longP_eq` and the like (use `fixRows_rowsOf`).

## References

- `Strata/Framework/Spec.lean`, `Strata/Framework/Flip.lean`,
  `Strata/Instances/Square/Options.lean`,
  `Strata/Instances/Rectangle/Options.lean`.
- Related: ADR-0018, ADR-0022.
