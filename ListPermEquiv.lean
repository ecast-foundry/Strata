module

public import Mathlib.Data.List.Perm
public import Mathlib.Data.List.Count

@[expose] public section

namespace ColumnarGSets

/-- **Contribución**: puente `List.Perm` de tamaño 3 → `Equiv.Perm (Fin 3)`.

  Dadas `a, b : Fin 3 → α` con `[a 0, a 1, a 2] ~ [b 0, b 1, b 2]`,
  existe `π : Equiv.Perm (Fin 3)` con `a (π.symm i) = b i` para todo `i`.

  Prueba por análisis de casos sobre el patrón de igualdades de `b`:
  1. `b 0 = b 1 = b 2` (constante)
  2. `b 0 = b 1 ≠ b 2`
  3. `b 1 = b 2 ≠ b 0`
  4. `b 0 = b 2 ≠ b 1`
  5. `b 0, b 1, b 2` todos distintos

  En cada caso, se usa `List.Perm.count_eq` para localizar las
  posiciones correspondientes en `a`. -/
lemma exists_perm_of_list_perm_3 [DecidableEq α] (a b : Fin 3 → α)
    (h : List.Perm [a 0, a 1, a 2] [b 0, b 1, b 2]) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, a (π.symm i) = b i := by
  -- Todo valor de b aparece en a
  have hba : ∀ i : Fin 3, b i = a 0 ∨ b i = a 1 ∨ b i = a 2 := by
    intro i
    have hmem : b i ∈ [a 0, a 1, a 2] := by
      rw [h.mem_iff]
      fin_cases i <;> simp
    simpa using hmem

  -- Conteo: para todo x, aparecen igual número de veces en [a] y [b]
  have hcount : ∀ x : α, [a 0, a 1, a 2].count x = [b 0, b 1, b 2].count x :=
    fun x => h.count_eq x

  -- Análisis de casos sobre el patrón de b
  by_cases h01 : b 0 = b 1
  · by_cases h12 : b 1 = b 2
    · -- Caso 1: b 0 = b 1 = b 2 (constante)
      subst h01; subst h12
      -- [b 0, b 0, b 0].count (b 0) = 3
      have h_count_b : [b 0, b 0, b 0].count (b 0) = 3 := by
        simp [List.count_cons, List.count_nil]
      have h_count_a : [a 0, a 1, a 2].count (b 0) = 3 := by
        rw [← hcount (b 0)]; exact h_count_b
      -- Los tres deben ser b 0 (cada uno aporta a lo más 1)
      have ha0 : a 0 = b 0 := by
        by_contra hne
        have : [a 0, a 1, a 2].count (b 0) ≤ 2 := by
          simp [List.count_cons, List.count_nil]
          -- count de b 0 en a 1 :: a 2 :: [] ≤ 2
          sorry
        omega
      have ha1 : a 1 = b 0 := by sorry
      have ha2 : a 2 = b 0 := by sorry
      refine ⟨1, fun i => ?_⟩
      fin_cases i
      · show a 0 = b 0; exact ha0
      · show a 1 = b 0; exact ha1
      · show a 2 = b 0; exact ha2
    · -- Caso 2: b 0 = b 1 ≠ b 2
      sorry
  · by_cases h12 : b 1 = b 2
    · -- Caso 3: b 1 = b 2 ≠ b 0
      sorry
    · by_cases h02 : b 0 = b 2
      · -- Caso 4: b 0 = b 2 ≠ b 1
        sorry
      · -- Caso 5: b 0, b 1, b 2 todos distintos
        sorry

end ColumnarGSets
