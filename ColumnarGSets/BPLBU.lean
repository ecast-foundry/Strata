/-!
# BPLBU: the BPL/BU dichotomy (paper §5, Prop. 5.10)

**Status**: superseded. Proposition 5.10 is proved in full in
`Instances/JAM/Dichotomy.lean` (`prop_5_10`). Former status: the "only if" direction was proved in
`Instances/JAM/Dichotomy.lean` (`not_chainsEquiv_BPL_BU_odd`: for odd `k`
there is no `G`-equivariant bijection, since `v` fixes BPL chains and no BU
chain), together with `card_orbits_BPL_eq_BU` (equal counts for all `k`)
and `fixed_BPL_eq_BU_even` (equal fixed-point counts of every `g` for even
`k`). The "if" direction (isomorphism for even `k`) is still pending; it
needs the marks of all subgroups and Lemma 4.5. This module stays reserved
for it. Paper's Proposition 5.10 (`prop:bplbu`): the BPL and BU chain sets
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
  closed forms), `Burnside/ElementClasses.lean` (the marks classification).
-/
