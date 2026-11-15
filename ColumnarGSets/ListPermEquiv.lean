module

public import Mathlib.Data.List.Count
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets

/-- **Contribución**: puente `List.Perm` de tamaño 3 → `Equiv.Perm (Fin 3)`.

  Dadas `a, b : Fin 3 → α` con `[a 0, a 1, a 2] ~ [b 0, b 1, b 2]`,
  existe `π : Equiv.Perm (Fin 3)` con `a (π.symm i) = b i` para todo `i`.

  Prueba por análisis de casos sobre el patrón de igualdades de `b`. -/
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

  by_cases h01 : b 0 = b 1
  · by_cases h12 : b 1 = b 2
    · -- Caso 1: b 0 = b 1 = b 2 (constante)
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
    · -- Caso 2: b 0 = b 1 ≠ b 2
      sorry
  · by_cases h12 : b 1 = b 2
    · -- Caso 3: b 1 = b 2 ≠ b 0
      sorry
    · by_cases h02 : b 0 = b 2
      · -- Caso 4: b 0 = b 2 ≠ b 1
        sorry
      · -- Caso 5: todos distintos
        have h_exists : ∀ i : Fin 3, ∃ j : Fin 3, a j = b i := by
          intro i
          rcases hba i with h0 | h0 | h0
          · exact ⟨0, h0.symm⟩
          · exact ⟨1, h0.symm⟩
          · exact ⟨2, h0.symm⟩
        let f : Fin 3 → Fin 3 := fun i => Classical.choose (h_exists i)
        have hf : ∀ i, a (f i) = b i := fun i => Classical.choose_spec (h_exists i)
        have hb_inj : Function.Injective b := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        have hf_inj : Function.Injective f := by
          intro i j hij
          apply hb_inj
          rw [← hf i, ← hf j, hij]
        have hf_bij : Function.Bijective f :=
          ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
        let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f hf_bij
        refine ⟨σ.symm, fun i => ?_⟩
        show a (σ.symm.symm i) = b i
        rw [Equiv.symm_symm]
        exact hf i

end ColumnarGSets
