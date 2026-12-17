# ADR 0022: One counting API, for any flip spec

## Status
Accepted (2026-12-16)

## Context

The count of orbits goes through five definitions: the rows fixed by `g`
(`fixRows`), the same computed on the group (`orbitFix`), the fixed chains
(`fixCount`), the profile of `g` (`profile`) and the fixed chains as a
function of the profile (`fixOfProfile`). They were written three times,
with their lemmas:

- for JAM, proved first (`Instances/JAM/Enumeration.lean`);
- for `FlipSpec` (ADR-0015);
- for a `ColumnarSpec` that is a flip spec through `ε : G →* ℤ/2`
  (ADR-0016), needed by the PbO-type cell.

The chiral split (`properSub`, `numAch`, `numCh`, `achiral_of_profile`, …)
was also written three times, and JAM's `tabFixed` was `fixOfProfile` under
another name. The copies were equal by `rfl`, but a lemma proved for one did
not rewrite a goal stated with another.

Alternatives:
- Keep `FlipSpec.fixRows`, … as abbreviations of the general ones. Rejected:
  `rw` looks for the head symbol, so two names still need two sets of lemmas.

## Decision

- The definitions and lemmas live once, in `ColumnarSpec`
  (`Framework/Flip.lean`, `Alphabets/FlipChirality.lean`).
- Each family gives only its `ε` and the proof that it is a flip spec:
  `FlipSpec.eps`, `FlipSpec.isFlip`; `JAM.eps`, `jamSpec_isFlip`;
  `PbO.eps`, `pboSpec_isFlip`.
- JAM keeps the statements with `|G| = 12` put in: `burnside_jam`,
  `achiral_jam`, `chiral_jam`.
- `ProductSpec.burnside_fixed` and its four companions are removed: only the
  copies used them.

## Consequences

### Positive
- A new cell needs an `ε` and a proof of `IsFlip` (usually `rfl`), nothing
  else, to count its stacks and their chirality.
- Shorter statements: `fixRows longP g` for
  `(rectPlanar Unit).fixRows longP g`.

### Negative
- With a **variable** spec, Lean does not find `S` from `F.eps` in reasonable
  time (timeout at `whnf`): pass it, `(S := F.toSpec.toSpec)`. With a concrete
  spec it is found.
- Renamed: `card_fixed_jam` is `ColumnarSpec.card_fixed_flip`; `tabFixed t n`
  is `fixOfProfile n t`; `tabFixed_values_*` are `fixedProfile_values_*`;
  `numAch R n` is `numAch ε R n`.

## References

- `Strata/Framework/Flip.lean`, `Strata/Alphabets/FlipChirality.lean`,
  `Strata/Instances/JAM/Enumeration.lean`.
- Related: ADR-0015, ADR-0016, ADR-0021.
