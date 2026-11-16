module

public import ColumnarGSets.Canonical
public import ColumnarGSets.ListPermEquiv
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic

/-!
# ColumnMultisets: legacy Theorem 3.10 (`jamEquiv_iff_cols`)

**Legacy status**: This module contains the paper's Theorem 3.10
(`jamEquiv_iff_cols`), which characterizes orbits as column multisets.
It is the *target* of the `ListPermEquiv` contribution, and uses the
legacy `Chain o Atom k`. Migration to `Orbits/Characterization.lean` is
pending ([ADR-0012](../../docs/adr/0012-legacy-migration-pending.md)).

## Main definitions

- `Column := Fin k → Token Atom`: a column of `k` tokens.
- `Chain.column a j := fun i => a.rows i j`: the `j`-th column of `a`.
- `Chain.cols a := {a.column 0, a.column 1, a.column 2}`: the multiset of
  columns.
- `v := (1, Multiplicative.ofAdd 1)`: the non-trivial element of the
  `ℤ/2` factor.

## Main results

- `fin3_perm_of_perm`, `multiset_perm_of_perm`: the multiset-level
  permutation lemmas.
- `column_smul_fst`: the action of `(π, 1)` on columns.
- `cols_smul_perm`: the column multiset is `S₃`-invariant.
- `v_mul_pi_v`, `v_mul_pi_one`, `v_sq`: the group algebra for `v`.
- `exists_perm_of_cols_eq`: **the bridge lemma** — if `cols a = cols b`,
  there is `π : Equiv.Perm (Fin 3)` with `(π, 1) • a = b`. Uses
  `ListPermEquiv.exists_perm_of_list_perm_3`.
- `jamEquiv_iff_cols`: **Theorem 3.10** (the main result).

## Implementation notes

**The bridge lemma `exists_perm_of_cols_eq`** is the key ingredient. It
reduces the multiset equality to a pure list problem, and uses the
original contribution `exists_perm_of_list_perm_3` from
`ColumnarGSets/ListPermEquiv.lean` (see
[ADR-0007](../../docs/adr/0007-list-perm-equiv-contribution.md)).

**The `chainToList`/`chainToNatList` distinction** does NOT apply here:
this module works on `Multiset`, not on `List`, so the multiset equality
is used directly, with `Multiset.coe_eq_coe` to convert to `List.Perm`.

**The `[DecidableEq Atom]` parameter** is required because `Multiset`
equality uses `DecidableEq` on the elements. `Token Atom` has
`DecidableEq` when `Atom` does.

## References

- Paper §4, Theorem 3.10 (`thm:colms`).
- Paper §4, Corollary 4.5 (`cor:coset`).
- [ADR-0007](../../docs/adr/0007-list-perm-equiv-contribution.md): the
  `ListPermEquiv` contribution, used here.
- [ADR-0012](../../docs/adr/0012-legacy-migration-pending.md): migration
  plan.
- Related: `ColumnarGSets/ListPermEquiv.lean` (the bridge),
  `KappaOptimal.lean` (uses the structural result).
-/

@[expose] public section

namespace ColumnarGSets

variable {Atom : Type} [DecidableEq Atom] {k : ℕ} {o : OptionType}

abbrev Column (Atom : Type) (k : ℕ) : Type := Fin k → Token Atom

def Chain.column (a : Chain o Atom k) (j : Fin 3) : Column Atom k :=
  fun i => a.rows i j

def Chain.cols (a : Chain o Atom k) : Multiset (Column Atom k) :=
  {a.column 0, a.column 1, a.column 2}

def v : G := (1, Multiplicative.ofAdd (1 : ZMod 2))

omit [DecidableEq Atom] in
lemma pair_smul_eq (π : Equiv.Perm (Fin 3)) (a : Chain o Atom k) :
    ((π, Multiplicative.ofAdd (1 : ZMod 2)) : G) • a
      = π • Chain.rowSignInvolution o a := by
  show π • Z2.action o (Multiplicative.ofAdd 1) a = π • Chain.rowSignInvolution o a
  have h : Z2.action o (Multiplicative.ofAdd (1 : ZMod 2)) a = a.rowSignInvolution o := by
    unfold Z2.action
    simp
  rw [h]

omit [DecidableEq Atom] in
lemma pair_one_smul_eq (π : Equiv.Perm (Fin 3)) (a : Chain o Atom k) :
    ((π, (1 : Multiplicative (ZMod 2))) : G) • a = π • a := by
  show π • Z2.action o 1 a = π • a
  have h : Z2.action o (1 : Multiplicative (ZMod 2)) a = a := by
    unfold Z2.action
    simp
  rw [h]

omit [DecidableEq Atom] in
@[simp] lemma v_smul (a : Chain o Atom k) :
    v • a = a.rowSignInvolution o := by
  have hv : v = ((1 : Equiv.Perm (Fin 3)), Multiplicative.ofAdd (1 : ZMod 2)) := rfl
  rw [hv, pair_smul_eq]
  simp

omit [DecidableEq Atom] in
theorem jamEquiv_iff_orbit_union (a b : Chain o Atom k) :
    JamEquiv o a b ↔
    (∃ π : Equiv.Perm (Fin 3), π • a = b) ∨
    (∃ π : Equiv.Perm (Fin 3), π • (v • a) = b) := by
  constructor
  · rintro ⟨⟨π, σ⟩, hg⟩
    have hσ : σ = 1 ∨ σ = Multiplicative.ofAdd (1 : ZMod 2) := by
      have : ∀ x : Multiplicative (ZMod 2),
          x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
      exact this σ
    rcases hσ with h0 | h1
    · left
      refine ⟨π, ?_⟩
      rw [← hg, h0, pair_one_smul_eq]
    · right
      refine ⟨π, ?_⟩
      rw [← hg, h1, v_smul, pair_smul_eq]
  · rintro (⟨π, hπ⟩ | ⟨π, hπ⟩)
    · exact ⟨(π, 1), by rw [pair_one_smul_eq]; exact hπ⟩
    · refine ⟨(π, Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
      rw [pair_smul_eq, ← hπ, v_smul]

lemma fin3_perm_of_perm (π : Equiv.Perm (Fin 3)) :
    List.Perm [π.symm 0, π.symm 1, π.symm 2] [0, 1, 2] := by
  revert π
  decide

lemma multiset_perm_of_perm {α : Type} (f : Fin 3 → α) (π : Equiv.Perm (Fin 3)) :
    ({f (π.symm 0), f (π.symm 1), f (π.symm 2)} : Multiset α) = {f 0, f 1, f 2} :=
  Multiset.coe_eq_coe.mpr ((fin3_perm_of_perm π).map f)

omit [DecidableEq Atom] in
lemma column_smul_fst (π : Equiv.Perm (Fin 3)) (a : Chain o Atom k) (j : Fin 3) :
    ((π, (1 : Multiplicative (ZMod 2))) • a).column j = a.column (π.symm j) := by
  funext i
  show ((π, (1 : Multiplicative (ZMod 2))) • a).rows i j = a.rows i (π.symm j)
  show (π • Z2.action o (1 : Multiplicative (ZMod 2)) a).rows i j = a.rows i (π.symm j)
  have h : Z2.action o (1 : Multiplicative (ZMod 2)) a = a := by
    unfold Z2.action
    simp
  rw [h]
  show (π • a).rows i j = a.rows i (π.symm j)
  rfl

omit [DecidableEq Atom] in
lemma cols_smul_perm (π : Equiv.Perm (Fin 3)) (a : Chain o Atom k) :
    Chain.cols ((π, (1 : Multiplicative (ZMod 2))) • a) = Chain.cols a := by
  unfold Chain.cols
  rw [column_smul_fst π a 0, column_smul_fst π a 1, column_smul_fst π a 2]
  exact multiset_perm_of_perm a.column π

lemma v_mul_pi_v (π : Equiv.Perm (Fin 3)) :
    v * ((π, Multiplicative.ofAdd (1 : ZMod 2)) : G)
      = ((π, (1 : Multiplicative (ZMod 2))) : G) := by
  show ((1 : Equiv.Perm (Fin 3)) * π,
        Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1) = (π, 1)
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1
      = (1 : Multiplicative (ZMod 2)) := by decide
  rw [one_mul, h2]

lemma v_mul_pi_one (π : Equiv.Perm (Fin 3)) :
    v * ((π, (1 : Multiplicative (ZMod 2))) : G)
      = ((π, Multiplicative.ofAdd (1 : ZMod 2)) : G) := by
  show ((1 : Equiv.Perm (Fin 3)) * π,
        Multiplicative.ofAdd (1 : ZMod 2) * 1) = (π, Multiplicative.ofAdd 1)
  rw [one_mul, mul_one]

lemma v_sq : v * v = 1 := by
  show ((1 : Equiv.Perm (Fin 3)) * 1,
        Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1)
      = ((1 : Equiv.Perm (Fin 3)), (1 : Multiplicative (ZMod 2)))
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1
      = (1 : Multiplicative (ZMod 2)) := by decide
  rw [mul_one, h2]

/-- **The multiset bridge**: if two chains have the same column multiset,
there is a permutation `π : Equiv.Perm (Fin 3)` with `(π, 1) • a = b`.

Reduces the multiset equality to a pure list problem via
`Multiset.coe_eq_coe`, then invokes `exists_perm_of_list_perm_3` from
`ListPermEquiv.lean`. This is the "backward direction" ingredient of
`jamEquiv_iff_cols`. -/
lemma exists_perm_of_cols_eq (a b : Chain o Atom k)
    (h : Chain.cols a = Chain.cols b) :
    ∃ π : Equiv.Perm (Fin 3), ((π, (1 : Multiplicative (ZMod 2))) : G) • a = b := by
  have h_perm : List.Perm [a.column 0, a.column 1, a.column 2]
                          [b.column 0, b.column 1, b.column 2] :=
    Multiset.coe_eq_coe.mp h
  obtain ⟨π, hπ⟩ := exists_perm_of_list_perm_3 a.column b.column h_perm
  refine ⟨π, ?_⟩
  apply Chain.ext
  funext i j
  have hcol : ((π, (1 : Multiplicative (ZMod 2))) • a).column j = b.column j := by
    rw [column_smul_fst π a j]
    exact hπ j
  exact congrFun hcol i

/-- **Theorem 3.10** (`thm:colms` of the paper): two JAM chains are
`JamEquiv` if and only if their column multisets coincide, up to the
action of the `ℤ/2` factor.

This is the core orbit-theoretic statement of the paper: the orbits of
`G = S₃ × ℤ/2` on `Chain o Atom k` are the `K`-orbits of the column
multiset.

Forward direction: from `JamEquiv` and `cols_smul_perm` (the column
multiset is invariant under `S₃`) plus the `ℤ/2` case split.

Backward direction: from `exists_perm_of_cols_eq`, which uses the
original contribution `exists_perm_of_list_perm_3` from
`ListPermEquiv.lean`. -/
theorem jamEquiv_iff_cols (a b : Chain o Atom k) :
    JamEquiv o a b ↔
    Chain.cols a = Chain.cols b ∨ Chain.cols a = Chain.cols (v • b) := by
  constructor
  · rintro ⟨⟨π, σ⟩, hg⟩
    have hσ : σ = 1 ∨ σ = Multiplicative.ofAdd 1 := by
      have : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
      exact this σ
    rcases hσ with h1 | hv
    · left
      rw [h1] at hg
      rw [← hg]
      exact (cols_smul_perm π a).symm
    · right
      rw [hv] at hg
      have hv_smul : v • ((π, Multiplicative.ofAdd (1 : ZMod 2)) • a)
          = ((π, (1 : Multiplicative (ZMod 2))) : G) • a := by
        rw [← mul_smul, v_mul_pi_v]
      rw [← hg, hv_smul]
      exact (cols_smul_perm π a).symm
  · rintro (h | h)
    · obtain ⟨π, hπ⟩ := exists_perm_of_cols_eq a b h
      exact ⟨(π, 1), hπ⟩
    · obtain ⟨π, hπ⟩ := exists_perm_of_cols_eq a (v • b) h
      refine ⟨((π, Multiplicative.ofAdd (1 : ZMod 2)) : G), ?_⟩
      have h1 : v • (((π, (1 : Multiplicative (ZMod 2))) : G) • a) = v • (v • b) := by
        rw [hπ]
      rw [show v • (((π, (1 : Multiplicative (ZMod 2))) : G) • a)
            = (v * ((π, (1 : Multiplicative (ZMod 2))) : G)) • a
            from (mul_smul v _ a).symm] at h1
      rw [v_mul_pi_one] at h1
      rw [show v • (v • b) = (v * v) • b from (mul_smul v v b).symm] at h1
      rw [v_sq, one_smul] at h1
      exact h1

end ColumnarGSets
