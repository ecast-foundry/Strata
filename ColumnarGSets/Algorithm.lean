/-!
# Algorithm: the canonical filtering algorithm (paper §7)

**Status**: superseded. The filter is formalized in `Framework/Filter.lean`
(`filterCanonical`, `filterCanonical_complete`, `filterCanonical_nonredundant`,
`length_filterCanonical`) and applied to JAM in `Instances/JAM/Filter.lean`.
Former status: placeholder, reserved for the formalization of
the paper's §7: the linear-time canonical filtering algorithm
(`filterCanonical`) and its correctness theorem
(`filterCanonical_spec`: the filter is complete and non-redundant).

The current version of the filter is described in the paper and
implemented in `canonJAM`; the Lean formalization is pending.

## References

- Paper §7, `def:problem` (canonical filtering problem).
- Paper Appendix, `app:algorithms` (pseudocode).
- Related: `Canonical.lean` (the canonical form `κ` used by the filter).
-/
