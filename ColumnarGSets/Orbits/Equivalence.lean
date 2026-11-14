module

public import ColumnarGSets.Core.Action
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}
variable {P : Type} [Group P] {K : Type} [Group K]
variable [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]

/-- Relación de equivalencia inducida por la acción de `P × K` sobre cadenas.

  `a ~ b` syss existe `g : P × K` con `g • a = b`. -/
def OrbitEquiv (a b : Chain A r k) : Prop :=
  ∃ g : P × K, g • a = b

lemma orbitEquiv_refl (a : Chain A r k) : OrbitEquiv a a :=
  ⟨1, one_smul _ _⟩

lemma orbitEquiv_symm {a b : Chain A r k}
    (h : OrbitEquiv a b) : OrbitEquiv b a := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, by rw [← hg, smul_smul, inv_mul_cancel, one_smul]⟩

lemma orbitEquiv_trans {a b c : Chain A r k}
    (hab : OrbitEquiv a b) (hbc : OrbitEquiv b c) : OrbitEquiv a c := by
  obtain ⟨g₁, h₁⟩ := hab
  obtain ⟨g₂, h₂⟩ := hbc
  exact ⟨g₂ * g₁, by rw [← smul_smul, h₁, h₂]⟩

/-- **`OrbitEquiv` es una relación de equivalencia**. -/
theorem orbitEquiv_equivalence :
    Equivalence (OrbitEquiv (A := A) (r := r) (k := k) (P := P) (K := K)) :=
  ⟨orbitEquiv_refl, orbitEquiv_symm, orbitEquiv_trans⟩

end ColumnarGSets.Core
