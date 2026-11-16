/-!
# BPLBU: the BPL/BU dichotomy (paper §5, Prop. 5.10)

**Status**: placeholder. This module is reserved for the formalization of
the paper's Proposition 5.10 (`prop:bplbu`): the BPL and BU chain sets
are `G`-isomorphic if and only if `k` is even.

The current version of the proof is in the paper (§5.4), and the
numerical verification of the closed-form coincidence is in
`Burnside/Enumeration.lean`. The full structural proof (via the marks
argument of `Lemma 4.5`) is pending.

## References

- Paper §5, Proposition 5.10 (`prop:bplbu`).
- Paper §5, Table `tab:marks-k2` (the marks of `X₂`).
- [ADR-0012](../../docs/adr/0012-legacy-migration-pending.md): placeholders
  and migration plan.
- Related: `Burnside/Enumeration.lean` (numerical coincidence of the
  closed forms), `Burnside/SubgroupClasses.lean` (the marks classification).
-/
