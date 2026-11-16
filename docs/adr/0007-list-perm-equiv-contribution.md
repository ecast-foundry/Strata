# ADR 0007: `ListPermEquiv` (original contribution)

## Status
Accepted

## Context

The paper's Theorem 3.10 (`jamEquiv_iff_cols`) states:

$$
a \sim b \iff \mathrm{cols}(a) = \mathrm{cols}(b) \lor
              \mathrm{cols}(a) = \mathrm{cols}(v \cdot b),
$$

where `cols(a)` is the multiset of the three columns of `a`. The proof
of the backward direction (`cols(a) = cols(b) → a ∼ b`) requires:

> If the column multiset of `a` equals that of `b`, then there exists
> `π : Equiv.Perm (Fin 3)` such that `(π, 1) · a = b`.

This is the "bridge" lemma: from **multiset equality** to **existence of
a permutation**. It is the key ingredient that makes the algorithmic
side of the paper (Theorem 3.11, `κ = min(κS3 a, κS3 (v · a))`) work.

**The problem in Mathlib4**: there is no `List.Perm.equiv` or
`Multiset.equiv` that extracts a `Equiv.Perm` from a `List.Perm` proof.
The closest is `List.Perm` (which relates two lists up to permutation)
and `Multiset.coe_eq_coe` (which converts `Multiset` equality to
`List.Perm`), but neither provides the permutation itself.
`Classical.choose` on `List.Perm` does not work directly because it does
not guarantee bijectivity in the presence of duplicates.

**Alternatives considered**:

1. **Use `Classical.choose` naively.** Rejected: fails with duplicates
   (if `b 0 = b 1`, `Classical.choose` might pick the same index twice,
   yielding a non-injective map).
2. **Use graph theory / matching.** Rejected: too heavy for a problem
   with only 3 elements.
3. **Reduce to a pure list problem and prove by cases on the multiplicity
   pattern.** Accepted.

## Decision

Reduce the original problem to a **pure list problem** and build the
bridge from scratch.

**The bridge lemma (in `ListPermEquiv.lean`)**:

```lean
lemma exists_perm_of_list_perm_3 [DecidableEq α] (a b : Fin 3 → α)
    (h : List.Perm [a 0, a 1, a 2] [b 0, b 1, b 2]) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, a (π.symm i) = b i
```

**Proof strategy**: 5 cases by multiplicity pattern of `b`:

1. **Constant** (`b 0 = b 1 = b 2`): `Equiv.Perm.refl` (`1`). The
   `List.Perm` forces `a 0 = a 1 = a 2 = b 0`, so the identity works.
2. **`b 0 = b 1 ≠ b 2`**: 3 subcases by position of `b 2` in `a`. Use
   `perm012.symm`, `Equiv.swap 1 2`, or `1` to align.
3. **`b 1 = b 2 ≠ b 0`**: 3 subcases, analogous to case 2.
4. **`b 0 = b 2 ≠ b 1`**: 3 subcases, analogous to case 2.
5. **All distinct**: `Classical.choose` works because each `b i` appears
   exactly once in `a`, so the map `i ↦ (index of b i in a)` is
   injective. Use `Equiv.ofBijective`.

In cases 2-4, the key is the **count argument**: if `b i` appears with
multiplicity 1 in `[b 0, b 1, b 2]`, then it also appears with
multiplicity 1 in `[a 0, a 1, a 2]` (by `List.Perm.count_eq`), so the
other two positions of `a` must carry the duplicated value.

**Helpers**:

- `perm012 : Equiv.Perm (Fin 3)` — the 3-cycle `(0 → 1, 1 → 2, 2 → 0)`,
  a top-level `def`.
- `loc`, `mk`, `hba`, `hab` — **local `have`s** inside the proof of
  `exists_perm_of_list_perm_3`, not top-level lemmas. `loc` provides
  witnesses ("every `b i` appears in `a`"); `mk` packages a bijection
  as an `Equiv.Perm`.

**Reduction (in `ColumnMultisets.lean`)**:

The bridge lemma is used in `ColumnMultisets.exists_perm_of_cols_eq`,
which converts column-multiset equality to a permutation:

```lean
lemma exists_perm_of_cols_eq (a b : Chain o Atom k)
    (h : Chain.cols a = Chain.cols b) :
    ∃ π : Equiv.Perm (Fin 3),
      ((π, (1 : Multiplicative (ZMod 2))) : G) • a = b := by
  have h_perm : List.Perm [a.column 0, a.column 1, a.column 2]
                          [b.column 0, b.column 1, b.column 2] :=
    Multiset.coe_eq_coe.mp h
  obtain ⟨π, hπ⟩ := exists_perm_of_list_perm_3 a.column b.column h_perm
  ...
```

This, in turn, closes the backward direction of `jamEquiv_iff_cols`
(Theorem 3.10).

## Consequences

### Positive

- The bridge lemma `exists_perm_of_list_perm_3` is **standalone** and
  reusable outside JAM: it only depends on `List.Perm` and
  `Equiv.Perm`, not on the JAM framework.
- The proof is by cases, so each case is independently checkable. If
  a case fails, the error is localized.
- The all-distinct case (case 5) is clean and reusable: any future
  `List.Perm` of distinct elements can use the same
  `Classical.choose` + `Equiv.ofBijective` pattern.
- This is an **original contribution**: Mathlib4 does not have
  `List.Perm.equiv`, and we built it for `n = 3`.

### Negative

- The proof is ~250 lines: 5 cases, several subcases, and considerable
  case analysis on `Fin 3` and `List.Perm`.
- The lemma is restricted to `n = 3` (which is what the paper needs for
  `r = 3`). Generalization to `n` arbitrary would require a different
  approach (matching algorithm + correctness proof).

### Neutral

- The bridge lemma is general over `α : Type` with `[DecidableEq α]`,
  so it is not JAM-specific. In the JAM context, `α = Column (Token Atom) k`,
  which has `DecidableEq` because `Token Atom` does.

## References

- Paper §4, Theorem 3.10 (`jamEquiv_iff_cols`).
- `ColumnarGSets/ListPermEquiv.lean` (the bridge lemma and `perm012`).
- `ColumnarGSets/ColumnMultisets.lean` (`exists_perm_of_cols_eq`, which
  uses the bridge).
- Related: [ADR-0013](0013-namespace-conventions.md) (namespace layout
  for `ListPermEquiv`).

## Changelog

- **2026-11-15**: corrected to reflect the actual implementation.
  `loc` and `mk` are local `have`s inside `exists_perm_of_list_perm_3`,
  not top-level lemmas. `exists_perm_of_cols_eq` lives in
  `ColumnMultisets.lean`, not in `ListPermEquiv.lean`. The decision
  (5-case bridge on `Fin 3`) is unchanged.
