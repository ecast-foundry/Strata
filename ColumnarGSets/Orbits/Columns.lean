module

public import ColumnarGSets.Core.Chain
public import Mathlib.Data.Multiset.Basic

/-!
# Columns: columns and column multisets of a chain

This module defines the two operations on chains that underlie the paper's
Theorem 3.10 (`jamEquiv_iff_cols`): the extraction of a single column, and
the multiset of all columns.

A column of `a : Chain A r k` is the `k`-tuple of atoms at a fixed
Wyckoff site `j : Fin r`. The **column multiset** `Chain.cols a` is the
multiset of the `r` columns of `a`. The paper's Theorem 3.10 says that
two chains are equivalent (under the symmetry group `G = S_r × K`) if and
only if their column multisets coincide, up to the `K`-action on the
columns. This reduces the orbit problem to a multiset comparison, which is
the basis of the linear-time canonical filter (Theorem 3.11).

## Main definitions

- `Chain.column (a : Chain A r k) (j : Fin r) : Column A k`: the `j`-th
  column of `a`, defined as `fun i => a i j`.
- `Chain.cols (a : Chain A r k) : Multiset (Column A k)`: the multiset
  `{a.column 0, a.column 1, ..., a.column (r-1)}` of the `r` columns of `a`.

## Main results

- None in this module. The structural results about `cols` (Theorem 3.10)
  are in the legacy `ColumnMultisets.lean`, and the optimal computation of
  `κ` (Theorem 3.11) is in `KappaOptimal.lean`.

## Implementation notes

The column multiset is defined via `Finset.univ.val.map a.column`, which
produces a `Multiset (Column A k)`. An alternative would be to use
`Finset.image`, but that would require `DecidableEq (Column A k)`, which
is not always available (and not needed for the multiset comparison).

The multiset is ordered as `{a.column 0, a.column 1, ..., a.column (r-1)}`,
which matches the paper's Definition 3.10. The multiset semantics ensures
that the *order* of the columns is irrelevant, which is exactly what the
`S_r` part of the symmetry group permutes.

## References

- Paper §4, Theorem 3.10 (column multiset characterization of orbits).
- Paper §4, Theorem 3.11 (`κ(a) = min(κS3 a, κS3 (v · a))`).
- [ADR-0007](../../docs/adr/0007-list-perm-equiv-contribution.md): the
  bridge from multiset equality to permutation existence, which is the
  key ingredient for Theorem 3.10's backward direction.
- Related: `ColumnMultisets.lean` (the legacy statement of Theorem 3.10),
  `KappaOptimal.lean` (the structural decomposition of `κ`).
-/

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}

def Chain.column (a : Chain A r k) (j : Fin r) : Column A k :=
  fun i => a i j

def Chain.cols (a : Chain A r k) : Multiset (Column A k) :=
  Finset.univ.val.map a.column

end ColumnarGSets.Core
