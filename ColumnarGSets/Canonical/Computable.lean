module

public import ColumnarGSets.Core.Order
public import ColumnarGSets.Core.Action
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}
variable {P : Type} [Group P] {K : Type} [Group K]
variable [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
variable [Fintype (P × K)] [LinearOrder A]

/-- Versión computable de `κ`: mínimo de la órbita de `a` bajo `chainLexLe`,
  computado con `foldr` sobre la lista finita de `P × K`. -/
def κComputable (a : Chain A r k) : Chain A r k :=
  (Finset.univ : Finset (P × K)).toList.foldr
    (fun g acc => if chainLexLe (g • a) acc then (g • a) else acc) a

/-! ### `κComputable a` está en la órbita de `a` -/

lemma foldr_mem (l : List (P × K)) (a : Chain A r k) :
    ∃ g : P × K, g • a =
      l.foldr (fun g acc => if chainLexLe (g • a) acc then (g • a) else acc) a := by
  induction l with
  | nil => exact ⟨1, (one_smul _ _).symm⟩
  | cons h t ih =>
    rw [List.foldr_cons]
    split_ifs with h_le
    · exact ⟨h, rfl⟩
    · exact ih

lemma κComputable_mem_orbit (a : Chain A r k) :
    ∃ g : P × K, g • a = κComputable a :=
  foldr_mem _ _

/-! ### `κComputable a` es el mínimo de la órbita -/

lemma foldr_le (l : List (P × K)) (a : Chain A r k) (g : P × K) (h_mem : g ∈ l) :
    chainLexLe
      (l.foldr (fun g acc => if chainLexLe (g • a) acc then (g • a) else acc) a)
      (g • a) = true := by
  induction l with
  | nil => simp at h_mem
  | cons h t ih =>
    rw [List.foldr_cons]
    by_cases h_le : chainLexLe (h • a) (List.foldr (fun g acc => if chainLexLe (g • a) acc then (g • a) else acc) a t) = true
    · rw [if_pos h_le]
      rcases List.mem_cons.mp h_mem with rfl | h_mem_t
      · exact chainLexLe_refl _
      · exact chainLexLe_trans h_le (ih h_mem_t)
    · rw [if_neg h_le]
      rcases List.mem_cons.mp h_mem with rfl | h_mem_t
      · rcases chainLexLe_total (h • a) (List.foldr (fun g acc => if chainLexLe (g • a) acc then (g • a) else acc) a t) with h1 | h1
        · exact absurd h1 h_le
        · exact h1
      · exact ih h_mem_t

lemma κComputable_isMin (a : Chain A r k) (g : P × K) :
    chainLexLe (κComputable a) (g • a) = true :=
  foldr_le _ _ g (by simp)

end ColumnarGSets.Core
