module

public import ColumnarGSets.Framework.Bridge
public import ColumnarGSets.Framework.Product

/-!
# Columns: the column multiset and Theorem 3.10 for any `r`

The multiset of columns of a chain is invariant under the column group
`P`, whatever `P` is. It is a **complete** invariant of the `P`-action
exactly when `P` realizes every permutation of the sites:

- if `S` is fully symmetric (`P = S_r`), two chains are `G`-equivalent iff
  some `t ∈ K` makes their column multisets equal (paper Thm 3.10,
  `thm:colms`, for any `r`);
- conversely, if the column multiset is a complete `P`-invariant and the
  alphabet has `r` distinct atoms, then `S` is fully symmetric.

So Theorem 3.10 is precisely the `P = S_r` statement; for a proper
subgroup (square or rectangular cells) the complete invariant is the
`P`-orbit of the tuple of columns (paper `rem:P-general-thmcolms`).

## Main definitions

- `ColumnarSpec.Chain.cols c`: the multiset of the `r` columns of `c`.

## Main results

- `cols_smul_P`: `P` does not change the column multiset (any `P`).
- `exists_cols_eq_of_equiv`: equivalent chains have equal column
  multisets up to some `t ∈ K` (any `P`; the necessary direction).
- `exists_P_of_cols_eq`: for fully symmetric specs, equal column
  multisets come from some `p ∈ P`.
- **`equiv_iff_cols`** (Thm 3.10, any `r`): for fully symmetric specs,
  `(∃ g, g • a = b) ↔ ∃ t ∈ K, cols (t • a) = cols b`.
- **`fullySymmetric_iff_cols_complete`**: given `r` distinct atoms, the
  column multiset is a complete `P`-invariant iff `S` is fully symmetric.

## References

- Paper §4, Thm 3.10 (`thm:colms`), `rem:P-general-thmcolms`.
- [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
- Replaced the legacy `ColumnMultisets.lean` (`r = 3`, removed,
  ADR-0012); `Framework/ListPermEquiv.lean` keeps the original `r = 3`
  bridge lemma as a standalone result.
-/

@[expose] public section

namespace ColumnarGSets.Framework

namespace ColumnarSpec

variable {S : ColumnarSpec} {k : ℕ}

/-- The multiset of the `r` columns of a chain. -/
def Chain.cols (c : S.Chain k) : Multiset (Fin k → S.A) :=
  Finset.univ.val.map c.column

/-- **The column group does not change the column multiset**, for any
`P`: it only relabels the columns. -/
lemma cols_smul_P (p : S.P) (c : S.Chain k) :
    (((p, 1) : S.P × S.K) • c).cols = c.cols := by
  unfold Chain.cols
  have h : (((p, 1) : S.P × S.K) • c).column = c.column ∘ ⇑((S.colAct p)⁻¹) :=
    funext (column_smul_P S p c)
  rw [h, map_univ_comp_equiv]

/-- **Necessary condition, for any `P`**: equivalent chains have equal
column multisets after some `t ∈ K`. -/
lemma exists_cols_eq_of_equiv {a b : S.Chain k} (h : ∃ g : S.P × S.K, g • a = b) :
    ∃ t : S.K, (((1, t) : S.P × S.K) • a).cols = b.cols := by
  obtain ⟨⟨p, t⟩, rfl⟩ := h
  exact ⟨t, by rw [← smul_one_smul p t a, cols_smul_P]⟩

variable [DecidableEq S.A]

/-- For a fully symmetric spec, chains with equal column multisets differ
by an element of `P`. -/
lemma exists_P_of_cols_eq (hS : S.FullySymmetric) {a b : S.Chain k}
    (h : a.cols = b.cols) : ∃ p : S.P, ((p, 1) : S.P × S.K) • a = b := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq h
  obtain ⟨p, hp⟩ := hS σ
  refine ⟨p, Chain.ext fun i j => ?_⟩
  rw [smul_apply, map_one, map_one, inv_one, hp]
  have := congrFun (hσ (σ⁻¹ j)) i
  simp only [Chain.column] at this
  rw [show σ (σ⁻¹ j) = j from Equiv.apply_symm_apply σ j] at this
  rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  exact this.symm

/-- **Theorem 3.10 for any number of sites `r`**: in a fully symmetric
columnar `G`-set, two chains are equivalent iff, after some `t ∈ K`,
they have the same multiset of columns. -/
theorem equiv_iff_cols (hS : S.FullySymmetric) (a b : S.Chain k) :
    (∃ g : S.P × S.K, g • a = b) ↔
      ∃ t : S.K, (((1, t) : S.P × S.K) • a).cols = b.cols := by
  refine ⟨exists_cols_eq_of_equiv, fun ⟨t, ht⟩ => ?_⟩
  obtain ⟨p, hp⟩ := exists_P_of_cols_eq hS ht
  exact ⟨(p, t), by rw [← smul_one_smul, hp]⟩

/-- **The column multiset is a complete `P`-invariant iff `P = S_r`.**
If the alphabet has `r` distinct atoms (an injection `Fin r → A`), then
"equal column multisets ⇒ same `P`-orbit" holds for all chains iff the
spec is fully symmetric. One layer already detects the difference. -/
theorem fullySymmetric_iff_cols_complete (e : Fin S.r → S.A) (he : Function.Injective e) :
    S.FullySymmetric ↔
      ∀ (k : ℕ) (a b : S.Chain k), a.cols = b.cols →
        ∃ p : S.P, ((p, 1) : S.P × S.K) • a = b := by
  refine ⟨fun hS k a b h => exists_P_of_cols_eq hS h, fun H σ => ?_⟩
  let a : S.Chain 1 := Chain.mk fun _ j => e j
  let b : S.Chain 1 := Chain.mk fun _ j => e (σ⁻¹ j)
  have hab : a.cols = b.cols := by
    unfold Chain.cols
    have : b.column = a.column ∘ ⇑σ⁻¹ := rfl
    rw [this, map_univ_comp_equiv]
  obtain ⟨p, hp⟩ := H 1 a b hab
  refine ⟨p, ?_⟩
  have hinv : (S.colAct p)⁻¹ = σ⁻¹ := by
    ext j
    have := congrArg (fun c : S.Chain 1 => c.rows 0 j) hp
    simp only [smul_apply, map_one, inv_one, Equiv.Perm.one_apply] at this
    exact congrArg Fin.val (he this)
  exact inv_injective hinv

end ColumnarSpec

end ColumnarGSets.Framework
