module

public import ColumnarGSets.Core.Action
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}

def OrbitEquiv (P : Type) [Group P] (K : Type) [Group K]
    [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
    (a b : Chain A r k) : Prop :=
  ∃ g : P × K, g • a = b

lemma orbitEquiv_refl (P : Type) [Group P] (K : Type) [Group K]
    [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
    (a : Chain A r k) : OrbitEquiv P K a a :=
  ⟨1, one_smul _ _⟩

lemma orbitEquiv_symm (P : Type) [Group P] (K : Type) [Group K]
    [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
    {a b : Chain A r k} (h : OrbitEquiv P K a b) : OrbitEquiv P K b a := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, by rw [← hg, smul_smul, inv_mul_cancel, one_smul]⟩

lemma orbitEquiv_trans (P : Type) [Group P] (K : Type) [Group K]
    [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
    {a b c : Chain A r k} (hab : OrbitEquiv P K a b) (hbc : OrbitEquiv P K b c) :
    OrbitEquiv P K a c := by
  obtain ⟨g₁, h₁⟩ := hab
  obtain ⟨g₂, h₂⟩ := hbc
  exact ⟨g₂ * g₁, by rw [← smul_smul, h₁, h₂]⟩

theorem orbitEquiv_equivalence (P : Type) [Group P] (K : Type) [Group K]
    [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A] :
    Equivalence (OrbitEquiv (A := A) (r := r) (k := k) P K) :=
  ⟨orbitEquiv_refl P K, orbitEquiv_symm P K, orbitEquiv_trans P K⟩

end ColumnarGSets.Core
