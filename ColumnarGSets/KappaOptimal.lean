import ColumnarGSets.Canonical
import ColumnarGSets.ColumnMultisets
import Mathlib.Data.Finset.Card

namespace ColumnarGSets

variable {Atom : Type} {k : ℕ} {o : OptionType}
variable [Fintype Atom] [LinearOrder Atom]

/-- La `S₃`-órbita de `b` como `Finset`. -/
noncomputable def orbitS3 (b : Chain o Atom k) : Finset (Chain o Atom k) := by
  classical
  exact (Finset.univ : Finset (Equiv.Perm (Fin 3))).image (fun π => π • b)

lemma mem_orbitS3_iff {b x : Chain o Atom k} :
    x ∈ orbitS3 b ↔ ∃ π : Equiv.Perm (Fin 3), π • b = x := by
  classical
  rw [orbitS3]
  simp [Finset.mem_image, eq_comm]

lemma orbitS3_nonempty (b : Chain o Atom k) : (orbitS3 b).Nonempty := by
  classical
  exact ⟨b, mem_orbitS3_iff.mpr ⟨1, one_smul _ _⟩⟩

/-- `κ_{S₃}(b)`: el mínimo de la `S₃`-órbita de `b`. -/
noncomputable def κS3 (b : Chain o Atom k) : Chain o Atom k :=
  Finset.min' (orbitS3 b) (orbitS3_nonempty b)

/-- `κ_{S₃}(b)` pertenece a la `S₃`-órbita de `b`. -/
lemma κS3_mem_orbitS3 (b : Chain o Atom k) : κS3 b ∈ orbitS3 b :=
  Finset.min'_mem _ _

/-- `κ_{S₃}(b) ≤ x` si `x` está en la `S₃`-órbita de `b`. -/
lemma κS3_le_of_mem {b x : Chain o Atom k} (h : x ∈ orbitS3 b) : κS3 b ≤ x :=
  Finset.min'_le _ _ h

/-- `κ_{S₃}(b)` es alcanzable por alguna permutación. -/
lemma κS3_achievable (b : Chain o Atom k) :
    ∃ π : Equiv.Perm (Fin 3), π • b = κS3 b := by
  have h := κS3_mem_orbitS3 b
  rwa [mem_orbitS3_iff] at h

/-- La órbita de `a` bajo `G` se descompone como unión de la `S₃`-órbita
de `a` y la `S₃`-órbita de `v • a`. -/
lemma orbitFinset_eq_union (a : Chain o Atom k) :
    orbitFinset a = orbitS3 a ∪ orbitS3 (v • a) := by
  classical
  ext x
  rw [Finset.mem_union, mem_orbitS3_iff, mem_orbitS3_iff, mem_orbitFinset_iff]
  exact jamEquiv_iff_orbit_union a x

/-- **Teorema 3.11 (parte estructural)**: `κ(a)` es el mínimo de los dos
`S₃`-mínimos. -/
theorem κ_eq_min_κS3 (a : Chain o Atom k) :
    κ a = min (κS3 a) (κS3 (v • a)) := by
  classical
  have heq : orbitFinset a = orbitS3 a ∪ orbitS3 (v • a) := orbitFinset_eq_union a
  apply le_antisymm
  · -- κ a ≤ min (κS3 a) (κS3 (v • a))
    apply le_min
    · -- κ a ≤ κS3 a
      apply Finset.min'_le
      rw [heq]
      exact Finset.mem_union_left _ (Finset.min'_mem _ _)
    · -- κ a ≤ κS3 (v • a)
      apply Finset.min'_le
      rw [heq]
      exact Finset.mem_union_right _ (Finset.min'_mem _ _)
  · -- min (κS3 a) (κS3 (v • a)) ≤ κ a
    have hκ : κ a ∈ orbitS3 a ∪ orbitS3 (v • a) := by
      rw [← heq]
      exact κ_mem_orbit a
    rw [Finset.mem_union] at hκ
    rcases hκ with h | h
    · calc min (κS3 a) (κS3 (v • a))
          ≤ κS3 a := min_le_left _ _
        _ ≤ κ a := Finset.min'_le _ _ h
    · calc min (κS3 a) (κS3 (v • a))
          ≤ κS3 (v • a) := min_le_right _ _
        _ ≤ κ a := Finset.min'_le _ _ h

end ColumnarGSets
