module

public import ColumnarGSets.Canonical
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets

variable {Atom : Type} {k : ℕ} {o : OptionType}

abbrev Column (Atom : Type) (k : ℕ) : Type := Fin k → Token Atom

def Chain.column (a : Chain o Atom k) (j : Fin 3) : Column Atom k :=
  fun i => a.rows i j

def Chain.cols (a : Chain o Atom k) : Multiset (Column Atom k) :=
  {a.column 0, a.column 1, a.column 2}

def v : G := (1, Multiplicative.ofAdd (1 : ZMod 2))

/-! ### Lemas viejos (usados por KappaOptimal) -/

lemma ofAdd_one_toAdd_ne_zero :
    (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)).toAdd ≠ 0 := by
  decide

lemma pair_smul_eq (π : Equiv.Perm (Fin 3)) (a : Chain o Atom k) :
    ((π, Multiplicative.ofAdd (1 : ZMod 2)) : G) • a
      = π • Chain.rowSignInvolution o a := by
  show π • Z2.action o (Multiplicative.ofAdd 1) a = π • Chain.rowSignInvolution o a
  have h : Z2.action o (Multiplicative.ofAdd (1 : ZMod 2)) a = a.rowSignInvolution o := by
    unfold Z2.action
    simp
  rw [h]

lemma pair_one_smul_eq (π : Equiv.Perm (Fin 3)) (a : Chain o Atom k) :
    ((π, (1 : Multiplicative (ZMod 2))) : G) • a = π • a := by
  show π • Z2.action o 1 a = π • a
  have h : Z2.action o (1 : Multiplicative (ZMod 2)) a = a := by
    unfold Z2.action
    simp
  rw [h]

@[simp] lemma v_smul (a : Chain o Atom k) :
    v • a = a.rowSignInvolution o := by
  have hv : v = ((1 : Equiv.Perm (Fin 3)), Multiplicative.ofAdd (1 : ZMod 2)) := rfl
  rw [hv, pair_smul_eq]
  simp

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

/-! ### `fin3_perm_of_perm` vía `decide` (con `revert`) -/

lemma fin3_perm_of_perm (π : Equiv.Perm (Fin 3)) :
    List.Perm [π.symm 0, π.symm 1, π.symm 2] [0, 1, 2] := by
  revert π
  decide

lemma multiset_perm_of_perm {α : Type} (f : Fin 3 → α) (π : Equiv.Perm (Fin 3)) :
    ({f (π.symm 0), f (π.symm 1), f (π.symm 2)} : Multiset α) = {f 0, f 1, f 2} :=
  Multiset.coe_eq_coe.mpr ((fin3_perm_of_perm π).map f)

/-! ### Invarianza de `cols` bajo `S₃` -/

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

lemma cols_smul_perm (π : Equiv.Perm (Fin 3)) (a : Chain o Atom k) :
    Chain.cols ((π, (1 : Multiplicative (ZMod 2))) • a) = Chain.cols a := by
  unfold Chain.cols
  rw [column_smul_fst π a 0, column_smul_fst π a 1, column_smul_fst π a 2]
  exact multiset_perm_of_perm a.column π

/-! ### Álgebra de grupo -/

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

/-! ### El puente `List.Perm → Equiv.Perm`

  **Problema puro sobre listas**, aislado de Chains y grupos. Recibe
  `a, b : Fin 3 → α` y una prueba de que las listas
  `[a 0, a 1, a 2]` y `[b 0, b 1, b 2]` son permutaciones.
  Devuelve `π : Equiv.Perm (Fin 3)` con `a (π.symm i) = b i` para todo `i`.

  Algoritmo de matching (por casos, tamaño 3):
  1. Encontrar `j₀ ∈ {0,1,2}` con `a j₀ = b 0` (existe por `h`).
  2. Encontrar `j₁ ∈ {0,1,2}\{j₀}` con `a j₁ = b 1`.
  3. `j₂` = el restante.
  4. `π = {j₀ ↦ 0, j₁ ↦ 1, j₂ ↦ 2}`.

  La prueba de correctitud requiere manejar los casos de duplicados. -/

lemma exists_perm_of_list_perm
    {α : Type} (a b : Fin 3 → α)
    (h : List.Perm [a 0, a 1, a 2] [b 0, b 1, b 2]) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, a (π.symm i) = b i := by
  sorry

/-! ### `exists_perm_of_cols_eq` cerrado módulo `exists_perm_of_list_perm` -/

lemma exists_perm_of_cols_eq (a b : Chain o Atom k)
    (h : Chain.cols a = Chain.cols b) :
    ∃ π : Equiv.Perm (Fin 3), ((π, (1 : Multiplicative (ZMod 2))) : G) • a = b := by
  have h_perm : List.Perm [a.column 0, a.column 1, a.column 2]
                          [b.column 0, b.column 1, b.column 2] :=
    Multiset.coe_eq_coe.mp h
  obtain ⟨π, hπ⟩ := exists_perm_of_list_perm a.column b.column h_perm
  refine ⟨π, ?_⟩
  apply Chain.ext
  funext i j
  have hcol : ((π, (1 : Multiplicative (ZMod 2))) • a).column j = b.column j := by
    rw [column_smul_fst π a j]
    exact hπ j
  exact congrFun hcol i

/-! ### Teorema principal -/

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
