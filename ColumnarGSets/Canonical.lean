import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import ColumnarGSets.Basic
import ColumnarGSets.GroupAction
import ColumnarGSets.Equivalence

namespace ColumnarGSets

variable {Atom : Type} {k : ℕ} {o : OptionType}
variable [Fintype Atom] [LinearOrder Atom]

/-! ### El orden total `s` (Definición 3.7) -/

noncomputable instance : LinearOrder (Token Atom) :=
  LinearOrder.lift' (Fintype.equivFin (Token Atom)) (Fintype.equivFin (Token Atom)).injective

noncomputable instance : LinearOrder (Row Atom) :=
  LinearOrder.lift' (Fintype.equivFin (Row Atom)) (Fintype.equivFin (Row Atom)).injective

noncomputable instance : LinearOrder (Chain o Atom k) :=
  LinearOrder.lift' (Fintype.equivFin (Chain o Atom k)) (Fintype.equivFin (Chain o Atom k)).injective

/-! ### La órbita como `Finset` y la definición de `κ` -/

/-- La órbita de `a` como un `Finset`. -/
noncomputable def orbitFinset (a : Chain o Atom k) : Finset (Chain o Atom k) := by
  classical
  exact (Finset.univ : Finset G).image (fun g => g • a)

lemma mem_orbitFinset_iff {a b : Chain o Atom k} :
    b ∈ orbitFinset a ↔ ∃ g : G, g • a = b := by
  classical
  simp [orbitFinset, Finset.mem_image]

lemma self_mem_orbitFinset (a : Chain o Atom k) : a ∈ orbitFinset a := by
  rw [mem_orbitFinset_iff]
  exact ⟨1, by simp⟩

lemma orbitFinset_nonempty (a : Chain o Atom k) : (orbitFinset a).Nonempty :=
  ⟨a, self_mem_orbitFinset a⟩

/-- `κ(a)`: el mínimo de la órbita de `a` bajo el orden `s` (Definición 3.8). -/
noncomputable def κ (a : Chain o Atom k) : Chain o Atom k :=
  Finset.min' (orbitFinset a) (orbitFinset_nonempty a)

lemma κ_mem_orbit (a : Chain o Atom k) : κ a ∈ orbitFinset a :=
  Finset.min'_mem _ _

lemma κ_le_of_mem {a b : Chain o Atom k} (hb : b ∈ orbitFinset a) : κ a ≤ b :=
  Finset.min'_le _ _ hb

/-! ### Teorema de Unicidad (Teorema 3.9) -/

lemma orbitFinset_eq_of_jamEquiv {a b : Chain o Atom k}
    (h : JamEquiv o a b) : orbitFinset a = orbitFinset b := by
  classical
  obtain ⟨g, hg⟩ := h
  ext x
  rw [mem_orbitFinset_iff, mem_orbitFinset_iff]
  constructor
  · rintro ⟨h', hh'⟩
    refine ⟨h' * g⁻¹, ?_⟩
    rw [← hg, smul_smul]
    simp [hh']
  · rintro ⟨h', hh'⟩
    refine ⟨h' * g, ?_⟩
    rw [← hh', ← hg, smul_smul]

lemma orbitFinset_eq_of_common_mem {a b x : Chain o Atom k}
    (hxa : x ∈ orbitFinset a) (hxb : x ∈ orbitFinset b) :
    orbitFinset a = orbitFinset b := by
  rw [mem_orbitFinset_iff] at hxa hxb
  obtain ⟨g₁, hg₁⟩ := hxa
  obtain ⟨g₂, hg₂⟩ := hxb
  apply orbitFinset_eq_of_jamEquiv
  refine ⟨g₂⁻¹ * g₁, ?_⟩
  -- hg₁ : g₁ • a = x,  hg₂ : g₂ • b = x
  -- Queremos: (g₂⁻¹ * g₁) • a = b.
  -- Paso 1: asociar el producto.
  rw [← smul_smul]
  -- Goal: g₂⁻¹ • (g₁ • a) = b
  rw [hg₁]
  -- Goal: g₂⁻¹ • x = b
  rw [← hg₂]
  -- Goal: g₂⁻¹ • (g₂ • b) = b
  rw [smul_smul]
  -- Goal: (g₂⁻¹ * g₂) • b = b
  simp
/-- **Teorema de Unicidad (Teorema 3.9)**: `κ(a) = κ(b) ↔ a ~ b`. -/
theorem κ_eq_iff (a b : Chain o Atom k) :
    κ a = κ b ↔ JamEquiv o a b := by
  constructor
  · intro h
    have ha : κ a ∈ orbitFinset a := κ_mem_orbit a
    have hb : κ b ∈ orbitFinset b := κ_mem_orbit b
    have ha' : κ b ∈ orbitFinset a := h ▸ ha
    have heq : orbitFinset a = orbitFinset b := orbitFinset_eq_of_common_mem ha' hb
    have ha_mem : a ∈ orbitFinset a := self_mem_orbitFinset a
    rw [heq] at ha_mem
    rw [mem_orbitFinset_iff] at ha_mem
    obtain ⟨g, hg⟩ := ha_mem
    exact ⟨g⁻¹, by rw [← hg]; simp⟩
  · intro h
    have heq : orbitFinset a = orbitFinset b := orbitFinset_eq_of_jamEquiv h
    have h1 : κ a ≤ κ b := κ_le_of_mem (heq.symm ▸ κ_mem_orbit b)
    have h2 : κ b ≤ κ a := κ_le_of_mem (heq ▸ κ_mem_orbit a)
    exact le_antisymm h1 h2

end ColumnarGSets
