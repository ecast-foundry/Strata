module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Multiset.Filter

/-!
# Bridge: equal multisets of values come from a permutation

For a finite index type `ι` and two functions `f g : ι → α`, the multisets
of values `{f i}` and `{g i}` coincide **if and only if** `f` and `g`
differ by a permutation of `ι`.

This generalizes `Framework.exists_perm_of_list_perm_3` (`Framework/ListPermEquiv.lean`) (`ι = Fin 3`,
proved by a 5-case analysis on multiplicities) to any finite `ι`, with a
case-free proof: equal multisets means equal fiber sizes, and the
permutation is glued from bijections between corresponding fibers
(`Equiv.ofFiberEquiv`).

It is the combinatorial core of the paper's Theorem 3.10 (`thm:colms`) for
arbitrary `r`: with `ι = Fin r` and `f, g` the column maps of two chains,
equal column multisets means that the columns of one chain are a
rearrangement of the columns of the other.

## Main results

- `card_fiber_eq_of_map_univ_eq`: equal multisets of values give fibers of
  equal sizes.
- **`exists_equiv_of_map_univ_eq`**: equal multisets of values give a
  permutation `σ` with `g ∘ σ = f`.
- `map_univ_eq_iff`: the converse, packaged as an `iff`.

## References

- Paper §4, Thm 3.10 (`thm:colms`), `rem:P-general-thmcolms`.
- [ADR-0007](../../docs/adr/0007-list-perm-equiv-contribution.md) (the
  `r = 3` bridge), [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
- Candidate for upstreaming to Mathlib.
-/

@[expose] public section

namespace ColumnarGSets.Framework

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Equal multisets of values give fibers of equal sizes. -/
lemma card_fiber_eq_of_map_univ_eq {f g : ι → α}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) (c : α) :
    Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
  have hc := congrArg (Multiset.count c) h
  rw [Multiset.count_map, Multiset.count_map] at hc
  rw [Fintype.card_subtype, Fintype.card_subtype]
  simpa [Finset.card, Finset.filter_val, eq_comm] using hc

/-- **Equal multisets of values come from a permutation**: if `f` and `g`
take the same values with the same multiplicities, then `g ∘ σ = f` for
some permutation `σ` of the index type. -/
theorem exists_equiv_of_map_univ_eq {f g : ι → α}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm ι, ∀ i, g (σ i) = f i :=
  ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (card_fiber_eq_of_map_univ_eq h c),
    Equiv.ofFiberEquiv_map _⟩

omit [DecidableEq α] in
/-- Reindexing by a permutation does not change the multiset of values. -/
lemma map_univ_comp_equiv (g : ι → α) (σ : Equiv.Perm ι) :
    Finset.univ.val.map (g ∘ σ) = Finset.univ.val.map g := by
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Two functions on a finite type have the same multiset of values iff
they differ by a permutation of the domain. -/
theorem map_univ_eq_iff {f g : ι → α} :
    Finset.univ.val.map f = Finset.univ.val.map g ↔ ∃ σ : Equiv.Perm ι, ∀ i, g (σ i) = f i := by
  refine ⟨exists_equiv_of_map_univ_eq, fun ⟨σ, hσ⟩ => ?_⟩
  rw [← map_univ_comp_equiv g σ]
  congr 1
  funext i
  exact (hσ i).symm

end ColumnarGSets.Framework
