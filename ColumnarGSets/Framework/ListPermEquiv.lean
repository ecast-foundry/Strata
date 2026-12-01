module

public import Mathlib.Data.List.Count
public import Mathlib.Tactic

/-!
# ListPermEquiv: original contribution — the bridge from `List.Perm` to
`Equiv.Perm`

**Status**: **Original contribution**, not legacy. This module builds
`exists_perm_of_list_perm_3`, the bridge from `List.Perm` to
`Equiv.Perm (Fin 3)`, which is the key ingredient for the paper's
Theorem 3.10 (`jamEquiv_iff_cols`). Mathlib4 does not have
`List.Perm.equiv`, so we built it here. See
[ADR-0007](../../../docs/adr/0007-list-perm-equiv-contribution.md).

It was used by the original JAM-specific proof of Theorem 3.10
(`ColumnMultisets.lean`, removed with the legacy layer, ADR-0012). The
framework now proves Theorem 3.10 for any `r` through
`Framework/Bridge.lean` (`exists_equiv_of_map_univ_eq`), which generalizes
this lemma from `Fin 3` to any finite index type. This module is kept as a
standalone result: it depends only on Mathlib and nothing imports it but
the root.

## Main definitions

- `perm012 : Equiv.Perm (Fin 3)`: the 3-cycle `(0 → 1, 1 → 2, 2 → 0)`.
- `exists_perm_of_list_perm_3 [DecidableEq α] (a b : Fin 3 → α)
  (h : List.Perm [a 0, a 1, a 2] [b 0, b 1, b 2]) :
  ∃ π : Equiv.Perm (Fin 3), ∀ i, a (π.symm i) = b i`:
  **the bridge lemma**.

## Main results

- `exists_perm_of_list_perm_3`: the core bridge lemma (5 cases by
  multiplicity pattern of `b`).

## Implementation notes

**The 5 cases** of `exists_perm_of_list_perm_3`:
1. **Constant** (`b 0 = b 1 = b 2`): `1` (the identity). The
   `List.Perm` forces `a 0 = a 1 = a 2 = b 0`, so the identity works.
2. **`b 0 = b 1 ≠ b 2`**: 3 subcases by position of `b 2` in `a`. Use
   `perm012.symm`, `Equiv.swap 1 2`, or `1` to align.
3. **`b 1 = b 2 ≠ b 0`**: 3 subcases, analogous to case 2.
4. **`b 0 = b 2 ≠ b 1`**: 3 subcases, analogous to case 2.
5. **All distinct**: `Classical.choose` on the "index of `b i` in `a`"
   map, which is injective because each `b i` appears exactly once.
   Use `Equiv.ofBijective`.

**In cases 2-4**, the key is the **count argument**: if `b i` has
multiplicity 1 in `[b 0, b 1, b 2]`, then by `List.Perm.count_eq` it also
has multiplicity 1 in `[a 0, a 1, a 2]`, so the other two positions of
`a` must carry the duplicated value.

**The lemma is general** over `α : Type` with `[DecidableEq α]`, so it
is reusable outside JAM. In the JAM context, `α = Column (Token Atom) k`.

## References

- Paper §4, Theorem 3.10 (`jamEquiv_iff_cols`).
- [ADR-0007](../../../docs/adr/0007-list-perm-equiv-contribution.md): the
  rationale and the 5-case proof strategy.
- Related: `Framework/Bridge.lean` (the generalization to any finite index
  type).
-/

@[expose] public section

namespace ColumnarGSets.Framework

/-- The 3-cycle `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0` on `Fin 3`.

Used in `exists_perm_of_list_perm_3` to align a duplicated value that
occupies an odd position in the case analysis. -/
def perm012 : Equiv.Perm (Fin 3) where
  toFun := fun i => Fin.cases 1 (Fin.cases 2 (fun _ => 0)) i
  invFun := fun i => Fin.cases 2 (Fin.cases 0 (fun _ => 1)) i
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- **The bridge lemma**: given two `Fin 3`-tuples `a b : Fin 3 → α` whose
lists `[a 0, a 1, a 2]` and `[b 0, b 1, b 2]` are permutations of each
other, construct a permutation `π : Equiv.Perm (Fin 3)` with
`a (π.symm i) = b i` for every `i ∈ Fin 3`.

This is `List.Perm.equiv` specialized to `Fin 3`. Mathlib has `List.Perm`
(permutation of lists) but no construction of the underlying `Equiv.Perm`;
moreover, `Classical.choose` on `List.Perm` does not suffice in the
presence of duplicates (it may pick the same index twice).

The proof proceeds by case analysis on the multiplicity pattern of `b`:

1. `b` constant (`b 0 = b 1 = b 2`): `π = 1`.
2. `b 0 = b 1 ≠ b 2`: 3 subcases, by position of the unique value `b 2`
   in `a`.
3. `b 1 = b 2 ≠ b 0`: 3 subcases, analogous to case 2.
4. `b 0 = b 2 ≠ b 1`: 3 subcases, analogous to case 2.
5. `b` pairwise distinct: `Classical.choose` on the "index of `b i` in
   `a`" map, which is injective because each `b i` occurs exactly once;
   package via `Equiv.ofBijective`.

In cases 2-4 the key input is a count argument: if `b i` has multiplicity
`1` in `[b 0, b 1, b 2]`, then by `List.Perm.count_eq` it also has
multiplicity `1` in `[a 0, a 1, a 2]`, so the other two positions of `a`
carry the duplicated value.

Used in `ColumnMultisets.exists_perm_of_cols_eq` to prove the backward
direction of Theorem 3.10 (`jamEquiv_iff_cols`): `cols a = cols b → a ∼ b`.

See `docs/adr/0007-list-perm-equiv-contribution.md` for the rationale. -/
lemma exists_perm_of_list_perm_3 [DecidableEq α] (a b : Fin 3 → α)
    (h : List.Perm [a 0, a 1, a 2] [b 0, b 1, b 2]) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, a (π.symm i) = b i := by
  have hba : ∀ i : Fin 3, b i = a 0 ∨ b i = a 1 ∨ b i = a 2 := by
    intro i
    have hmem : b i ∈ [a 0, a 1, a 2] := by
      rw [h.mem_iff]; fin_cases i <;> simp
    simpa using hmem
  have hab : ∀ i : Fin 3, a i = b 0 ∨ a i = b 1 ∨ a i = b 2 := by
    intro i
    have hmem : a i ∈ [b 0, b 1, b 2] := by
      rw [← h.mem_iff]; fin_cases i <;> simp
    simpa using hmem

  have loc : ∀ i : Fin 3, ∃ j : Fin 3, a j = b i := by
    intro i
    rcases hba i with h0 | h0 | h0
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h0.symm⟩
    · exact ⟨2, h0.symm⟩

  have mk : ∀ (f : Fin 3 → Fin 3), Function.Injective f →
      (∀ i, a (f i) = b i) → ∃ π : Equiv.Perm (Fin 3), ∀ i, a (π.symm i) = b i :=
    fun f hf_inj hf => by
      have hf_bij : Function.Bijective f :=
        ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
      let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f hf_bij
      exact ⟨σ.symm, fun i => by
        show a (σ.symm.symm i) = b i
        rw [Equiv.symm_symm]
        exact hf i⟩

  by_cases h01 : b 0 = b 1
  · by_cases h12 : b 1 = b 2
    ·
      have hb02 : b 0 = b 2 := h01.trans h12
      have ha_eq : ∀ i, a i = b 0 := by
        intro i
        rcases hab i with h0 | h0 | h0
        · exact h0
        · rw [h0, ← h01]
        · rw [h0, ← hb02]
      refine ⟨1, fun i => ?_⟩
      fin_cases i
      · show a 0 = b 0; exact ha_eq 0
      · show a 1 = b 1; rw [← h01]; exact ha_eq 1
      · show a 2 = b 2; rw [← hb02]; exact ha_eq 2
    ·
      have h02 : b 0 ≠ b 2 := fun hh => h12 (h01.symm.trans hh)
      have hcnt : [a 0, a 1, a 2].count (b 2) = 1 := by
        rw [h.count_eq]
        rw [show [b 0, b 1, b 2] = b 0 :: b 1 :: b 2 :: [] from rfl]
        rw [List.count_cons, List.count_cons, List.count_cons]
        have e1 : (if (b 0 == b 2) then 1 else 0) = 0 := by rw [ite_eq_right]; simp [h02]
        have e2 : (if (b 1 == b 2) then 1 else 0) = 0 := by rw [ite_eq_right]; simp [fun hh => h12 hh]
        have e3 : (if (b 2 == b 2) then 1 else 0) = 1 := by simp
        rw [e1, e2, e3]; simp [List.count_nil]
      obtain ⟨p₀, hp₀⟩ := loc 2
      have h_other_ne : ∀ j : Fin 3, j ≠ p₀ → a j ≠ b 2 := by
        intro j hj h_eq
        have hge : [a 0, a 1, a 2].count (b 2) ≥ 2 := by
          rw [show [a 0, a 1, a 2] = a 0 :: a 1 :: a 2 :: [] from rfl]
          rw [List.count_cons, List.count_cons, List.count_cons]
          fin_cases p₀ <;> fin_cases j <;> simp_all
        omega
      have h_other_b0 : ∀ j : Fin 3, j ≠ p₀ → a j = b 0 := by
        intro j hj
        rcases hab j with h0 | h0 | h0
        · exact h0
        · rw [h0]; exact h01.symm
        · exact absurd h0 (h_other_ne j hj)
      fin_cases p₀
      · have ha1 : a 1 = b 0 := h_other_b0 1 (by decide)
        have ha2 : a 2 = b 0 := h_other_b0 2 (by decide)
        have hp₀' : a 0 = b 2 := hp₀
        refine ⟨perm012.symm, fun i => ?_⟩
        fin_cases i
        · show a 1 = b 0; exact ha1
        · show a 2 = b 1; rw [ha2]; exact h01
        · show a 0 = b 2; exact hp₀'
      · have ha0 : a 0 = b 0 := h_other_b0 0 (by decide)
        have ha2 : a 2 = b 0 := h_other_b0 2 (by decide)
        have hp₀' : a 1 = b 2 := hp₀
        refine ⟨Equiv.swap 1 2, fun i => ?_⟩
        fin_cases i
        · show a (Equiv.swap 1 2 0) = b 0
          rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)]
          exact ha0
        · show a (Equiv.swap 1 2 1) = b 1
          rw [Equiv.swap_apply_left, ha2]
          exact h01
        · show a (Equiv.swap 1 2 2) = b 2
          rw [Equiv.swap_apply_right]
          exact hp₀'
      · have ha0 : a 0 = b 0 := h_other_b0 0 (by decide)
        have ha1 : a 1 = b 0 := h_other_b0 1 (by decide)
        have hp₀' : a 2 = b 2 := hp₀
        refine ⟨1, fun i => ?_⟩
        fin_cases i
        · show a 0 = b 0; exact ha0
        · show a 1 = b 1; rw [ha1]; exact h01
        · show a 2 = b 2; exact hp₀'
  · by_cases h12 : b 1 = b 2
    ·
      have h10 : b 1 ≠ b 0 := fun hh => h01 hh.symm
      have h20 : b 2 ≠ b 0 := fun hh => h10 (h12.trans hh)
      have hcnt : [a 0, a 1, a 2].count (b 0) = 1 := by
        rw [h.count_eq]
        rw [show [b 0, b 1, b 2] = b 0 :: b 1 :: b 2 :: [] from rfl]
        rw [List.count_cons, List.count_cons, List.count_cons]
        have e1 : (if (b 0 == b 0) then 1 else 0) = 1 := by simp
        have e2 : (if (b 1 == b 0) then 1 else 0) = 0 := by rw [ite_eq_right]; simp [h10]
        have e3 : (if (b 2 == b 0) then 1 else 0) = 0 := by rw [ite_eq_right]; simp [h20]
        rw [e1, e2, e3]; simp [List.count_nil]
      obtain ⟨p₀, hp₀⟩ := loc 0
      have h_other_ne : ∀ j : Fin 3, j ≠ p₀ → a j ≠ b 0 := by
        intro j hj h_eq
        have hge : [a 0, a 1, a 2].count (b 0) ≥ 2 := by
          rw [show [a 0, a 1, a 2] = a 0 :: a 1 :: a 2 :: [] from rfl]
          rw [List.count_cons, List.count_cons, List.count_cons]
          fin_cases p₀ <;> fin_cases j <;> simp_all
        omega
      have h_other_b1 : ∀ j : Fin 3, j ≠ p₀ → a j = b 1 := by
        intro j hj
        rcases hab j with h0 | h0 | h0
        · exact absurd h0 (h_other_ne j hj)
        · exact h0
        · rw [h0]; exact h12.symm
      fin_cases p₀
      · have ha1 : a 1 = b 1 := h_other_b1 1 (by decide)
        have ha2 : a 2 = b 1 := h_other_b1 2 (by decide)
        have hp₀' : a 0 = b 0 := hp₀
        refine ⟨1, fun i => ?_⟩
        fin_cases i
        · show a 0 = b 0; exact hp₀'
        · show a 1 = b 1; exact ha1
        · show a 2 = b 2; rw [ha2]; exact h12
      · have ha0 : a 0 = b 1 := h_other_b1 0 (by decide)
        have ha2 : a 2 = b 1 := h_other_b1 2 (by decide)
        have hp₀' : a 1 = b 0 := hp₀
        refine mk (fun i => if i = 0 then 1 else if i = 1 then 0 else 2) ?_ ?_
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        · intro i
          fin_cases i
          · show a 1 = b 0; exact hp₀'
          · show a 0 = b 1; exact ha0
          · show a 2 = b 2; rw [ha2]; exact h12
      · have ha0 : a 0 = b 1 := h_other_b1 0 (by decide)
        have ha1 : a 1 = b 1 := h_other_b1 1 (by decide)
        have hp₀' : a 2 = b 0 := hp₀
        refine mk (fun i => if i = 0 then 2 else if i = 1 then 0 else 1) ?_ ?_
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        · intro i
          fin_cases i
          · show a 2 = b 0; exact hp₀'
          · show a 0 = b 1; exact ha0
          · show a 1 = b 2; rw [ha1]; exact h12
    · by_cases h02 : b 0 = b 2
      ·
        have h12' : b 2 ≠ b 1 := fun hh => h01 (h02.trans hh)
        have hcnt : [a 0, a 1, a 2].count (b 1) = 1 := by
          rw [h.count_eq]
          rw [show [b 0, b 1, b 2] = b 0 :: b 1 :: b 2 :: [] from rfl]
          rw [List.count_cons, List.count_cons, List.count_cons]
          have e1 : (if (b 0 == b 1) then 1 else 0) = 0 := by rw [ite_eq_right]; simp [h01]
          have e2 : (if (b 1 == b 1) then 1 else 0) = 1 := by simp
          have e3 : (if (b 2 == b 1) then 1 else 0) = 0 := by rw [ite_eq_right]; simp [h12']
          rw [e1, e2, e3]; simp [List.count_nil]
        obtain ⟨p₀, hp₀⟩ := loc 1
        have h_other_ne : ∀ j : Fin 3, j ≠ p₀ → a j ≠ b 1 := by
          intro j hj h_eq
          have hge : [a 0, a 1, a 2].count (b 1) ≥ 2 := by
            rw [show [a 0, a 1, a 2] = a 0 :: a 1 :: a 2 :: [] from rfl]
            rw [List.count_cons, List.count_cons, List.count_cons]
            fin_cases p₀ <;> fin_cases j <;> simp_all
          omega
        have h_other_b0 : ∀ j : Fin 3, j ≠ p₀ → a j = b 0 := by
          intro j hj
          rcases hab j with h0 | h0 | h0
          · exact h0
          · exact absurd h0 (h_other_ne j hj)
          · rw [h0]; exact h02.symm
        fin_cases p₀
        · have ha1 : a 1 = b 0 := h_other_b0 1 (by decide)
          have ha2 : a 2 = b 0 := h_other_b0 2 (by decide)
          have hp₀' : a 0 = b 1 := hp₀
          refine mk (fun i => if i = 0 then 1 else if i = 1 then 0 else 2) ?_ ?_
          · intro i j hij
            fin_cases i <;> fin_cases j <;> simp_all
          · intro i
            fin_cases i
            · show a 1 = b 0; exact ha1
            · show a 0 = b 1; exact hp₀'
            · show a 2 = b 2; rw [ha2]; exact h02
        · have ha0 : a 0 = b 0 := h_other_b0 0 (by decide)
          have ha2 : a 2 = b 0 := h_other_b0 2 (by decide)
          have hp₀' : a 1 = b 1 := hp₀
          refine ⟨1, fun i => ?_⟩
          fin_cases i
          · show a 0 = b 0; exact ha0
          · show a 1 = b 1; exact hp₀'
          · show a 2 = b 2; rw [ha2]; exact h02
        · have ha0 : a 0 = b 0 := h_other_b0 0 (by decide)
          have ha1 : a 1 = b 0 := h_other_b0 1 (by decide)
          have hp₀' : a 2 = b 1 := hp₀
          refine mk (fun i => if i = 0 then 0 else if i = 1 then 2 else 1) ?_ ?_
          · intro i j hij
            fin_cases i <;> fin_cases j <;> simp_all
          · intro i
            fin_cases i
            · show a 0 = b 0; exact ha0
            · show a 2 = b 1; exact hp₀'
            · show a 1 = b 2; rw [ha1]; exact h02
      ·
        let f : Fin 3 → Fin 3 := fun i => Classical.choose (loc i)
        have hf : ∀ i, a (f i) = b i := fun i => Classical.choose_spec (loc i)
        have hb_inj : Function.Injective b := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        have hf_inj : Function.Injective f := by
          intro i j hij
          apply hb_inj
          rw [← hf i, ← hf j, hij]
        exact mk f hf_inj hf

end ColumnarGSets.Framework
