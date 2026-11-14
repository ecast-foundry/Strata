import ColumnarGSets.Canonical
import Mathlib.Data.Multiset.Basic

namespace ColumnarGSets

variable {Atom : Type} {k : ℕ} {o : OptionType}

/-- Una columna de una cadena es un vector de `k` tokens. -/
abbrev Column (Atom : Type) (k : ℕ) : Type := Fin k → Token Atom

/-- La `j`-ésima columna de una cadena `a`. -/
def Chain.column (a : Chain o Atom k) (j : Fin 3) : Column Atom k :=
  fun i => a.rows i j

/-- El multiconjunto de las tres columnas de `a`. -/
def Chain.cols (a : Chain o Atom k) : Multiset (Column Atom k) :=
  {a.column 0, a.column 1, a.column 2}

/-- La involución no trivial de ℤ/2 vista como elemento de `G`. -/
def v : G := (1, Multiplicative.ofAdd (1 : ZMod 2))

/-- `(ofAdd 1).toAdd ≠ 0` en `ZMod 2`. -/
lemma ofAdd_one_toAdd_ne_zero :
    (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)).toAdd ≠ 0 := by
  decide

/-- El smul de `(π, ofAdd 1)` sobre `a` es `π • rowSignInvolution o a`. -/
lemma pair_smul_eq (π : Equiv.Perm (Fin 3)) (a : Chain o Atom k) :
    ((π, Multiplicative.ofAdd (1 : ZMod 2)) : G) • a
      = π • Chain.rowSignInvolution o a := by
  show π • Z2.action o (Multiplicative.ofAdd 1) a = π • Chain.rowSignInvolution o a
  simp [Z2.action, ofAdd_one_toAdd_ne_zero]

/-- El smul de `(π, 1)` sobre `a` es `π • a`. -/
lemma pair_one_smul_eq (π : Equiv.Perm (Fin 3)) (a : Chain o Atom k) :
    ((π, (1 : Multiplicative (ZMod 2))) : G) • a = π • a := by
  show π • Z2.action o 1 a = π • a
  simp

/-- `v • a = rowSignInvolution o a`. -/
@[simp] lemma v_smul (a : Chain o Atom k) :
    v • a = a.rowSignInvolution o := by
  have hv : v = ((1 : Equiv.Perm (Fin 3)), Multiplicative.ofAdd (1 : ZMod 2)) := rfl
  rw [hv, pair_smul_eq]
  simp

/-- **Descomposición orbital**: `a ~ b` si y solo si `b` está en la
`S₃`-órbita de `a` o en la `S₃`-órbita de `v • a`. -/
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

/-- **Teorema 3.10 (`thm:colms`)**: versión multiset.

  TODO: probar. Requiere el puente "multiconjunto igual ⟹ permutación de índices"
  (resultado estándar sobre `Multiset`/`List.Perm`). La dirección `→` se puede
  obtener de `jamEquiv_iff_orbit_union` + invarianza de `Chain.cols` bajo `S₃`. -/
theorem jamEquiv_iff_cols (a b : Chain o Atom k) :
    JamEquiv o a b ↔
    Chain.cols a = Chain.cols b ∨ Chain.cols a = Chain.cols (v • b) := by
  sorry

end ColumnarGSets
