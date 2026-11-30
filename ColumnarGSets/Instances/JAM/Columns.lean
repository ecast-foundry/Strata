module

public import ColumnarGSets.Instances.JAM.Canonical
public import ColumnarGSets.Framework.Columns

/-!
# JAM column multisets: Theorem 3.10 as a corollary of the framework

The paper's Theorem 3.10 (`thm:colms`) for JAM, in its original form

  `a ~ b ↔ cols a = cols b ∨ cols a = cols (v • b)`,

obtained from the general `ColumnarSpec.equiv_iff_cols` (any `r`, any `K`)
using that JAM is fully symmetric and that `K = ℤ/2 = {1, v}`. Neither
`ListPermEquiv.lean` nor the legacy `ColumnMultisets.lean` is used.

## Main results

- **`jamEquiv_iff_cols`**: Theorem 3.10 for JAM, for planar and buckled
  options and any token alphabet with decidable equality.

## References

- Paper §4, Thm 3.10 (`thm:colms`).
- [ADR-0015](../../../docs/adr/0015-columnar-spec-general-site-group.md).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Framework.ColumnarSpec

variable {Atom : Type} {o : OptionType} {k : ℕ} [DecidableEq Atom]

/-- **Theorem 3.10 for JAM**, from the framework: two chains are
`JamEquiv` iff they have the same column multiset, or the first has the
column multiset of `v` applied to the second. -/
theorem jamEquiv_iff_cols (a b : (jamSpec Atom o).Chain k) :
    JamEquiv o (toLegacy a) (toLegacy b) ↔
      a.cols = b.cols ∨ a.cols = (((1, Z2.v) : Gs Atom o) • b).cols := by
  rw [jamEquiv_toLegacy_iff]
  have hsymm : (∃ g : Gs Atom o, g • a = b) ↔ ∃ g : Gs Atom o, g • b = a :=
    ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
     fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩
  rw [hsymm, equiv_iff_cols (jamSpec_fullySymmetric Atom o)]
  constructor
  · rintro ⟨t, ht⟩
    rcases Z2.eq_one_or_eq_v t with h | h
    · left
      rw [← ht]
      exact congrArg Chain.cols (by rw [h]; exact one_smul (Gs Atom o) b)
    · right
      rw [← ht, h]
  · rintro (h | h)
    · exact ⟨1, by rw [h]; exact congrArg Chain.cols (one_smul (Gs Atom o) b)⟩
    · exact ⟨Z2.v, h.symm⟩

end ColumnarGSets.Instances.JAM
