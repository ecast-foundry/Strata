# ADR 0014: The 10 conjugacy classes of subgroups of `G = S₃ × ℤ/2`

## Status
Accepted; **implemented** (ROADMAP §F). On 2026-12-01 the checks moved from
`native_decide` to the kernel, and the list was proved complete and
irredundant (`Burnside/CayleyGZ2.lean`, `exists_conj_subgroupOf`; JAM
`subgroup_classification`, `classification_unique`).

## Context

The paper's Burnside ring / table of marks framework (§5.1–5.2) requires
the **10 conjugacy classes of subgroups** of `G = S₃ × ℤ/2`. This is
**distinct from** the 6 conjugacy classes of **elements** (which are
handled in [ADR-0009](0009-element-classes-explicit.md) and are the input
to Burnside's lemma).

The 10 subgroup classes are listed in the paper's `tab:subgroups`
(Table 3), with representatives, orders, indices, normalizer orders, and
class sizes:

| # | Representative | Order | Index | \|N_G\| | Class size |
|---|---|---|---|---|---|
| U1 | {e} | 1 | 12 | 12 | 1 |
| U2 | ⟨v⟩ | 2 | 6 | 12 | 1 |
| U3 | ⟨τ⟩ | 2 | 6 | 4 | 3 |
| U4 | ⟨τv⟩ | 2 | 6 | 4 | 3 |
| U5 | ⟨c⟩ | 3 | 4 | 12 | 1 |
| U6 | ⟨v, τ⟩ | 4 | 3 | 4 | 3 |
| U7 | S₃ × {e} | 6 | 2 | 12 | 1 |
| U8 | ⟨c, τv⟩ | 6 | 2 | 12 | 1 |
| U9 | ⟨cv⟩ | 6 | 2 | 12 | 1 |
| U10 | G | 12 | 1 | 12 | 1 |

The file `Burnside/SubgroupClasses.lean` was renamed to
`Burnside/ElementClasses.lean` on 2026-11-15 (see ADR-0009 Changelog),
freeing the `SubgroupClasses` name for this purpose.

## Decision

Formalize the 10 subgroup classes in a new file
`Burnside/SubgroupClasses.lean`, following the pattern of
`Burnside/ElementClasses.lean` (ADR-0009):

- Each subgroup as a `Finset GZ2` literal (its elements).
- Each conjugacy class as a `Finset (Finset GZ2)` (its conjugates).
- Verify with `native_decide`:
  - Subgroup orders: `card U1 = 1`, `card U2 = 2`, ..., `card U10 = 12`.
  - Class sizes: `card C_1 = 1`, `card C_3 = 3`, ...
  - Disjointness and union covering all subgroups.
  - Sum of class sizes = 16 (total number of subgroups of G).
- Compute the 10×10 table of marks (paper `App. tab:marks`).
- Formalize `Lemma 4.5` (`lem:marks-class`): two finite G-sets are
  isomorphic iff they have the same marks.

## Consequences

### Positive

- Unlocks the Burnside ring / table of marks framework (§5.1–5.2).
- Prerequisite for the BPL/BU dichotomy (paper Prop. 5.10) and for
  USCI-CF (§5.4).
- Rename of `ElementClasses.lean` (ADR-0009) already freed the name.

### Negative

- Larger than the element case: 10 classes of subgroups, each of size
  up to 12, plus the 10×10 marks matrix.
- Pfeiffer's formula has a multiplicity factor that affects exactly the
  entries (3,1), (4,1), (6,1), (6,2) of the marks table; these need
  careful handling.

### Neutral

- The implementation is deferred until after the paper and the algebraic
  Burnside work (see ROADMAP §F).

## References

- Paper §5, `lem:subgroups` and `tab:subgroups`.
- Paper §5, `prop:tables` and `App. tab:marks`.
- Paper §5.1–5.2, Burnside ring and table of marks.
- [ADR-0009](0009-element-classes-explicit.md): the 6 **element** classes
  (for Burnside's lemma, distinct from the subgroup classes here).
- Related: `ColumnarGSets/Burnside/ElementClasses.lean` (pattern to
  follow).
