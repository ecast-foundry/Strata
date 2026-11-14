module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import ColumnarGSets.GroupAction

@[expose] public section

namespace ColumnarGSets

variable {Atom : Type} {k : ℕ}

/-- La relación de equivalencia `~`: `a ~ b` si existe `g : G` con `g • a = b`
  (Definición 3.5 del artículo). -/
def JamEquiv (o : OptionType) (a b : Chain o Atom k) : Prop :=
  ∃ g : G, g • a = b

/-- `~` es reflexiva: la identidad de `G` fija cualquier cadena. -/
lemma jamEquiv_refl (o : OptionType) (a : Chain o Atom k) : JamEquiv o a a :=
  ⟨1, one_smul G a⟩

/-- `~` es simétrica: si `g • a = b`, entonces `g⁻¹ • b = a`. -/
lemma jamEquiv_symm (o : OptionType) {a b : Chain o Atom k}
    (h : JamEquiv o a b) : JamEquiv o b a := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, by rw [← hg, smul_smul, inv_mul_cancel, one_smul]⟩

/-- `~` es transitiva: si `g₁ • a = b` y `g₂ • b = c`, entonces `(g₂ * g₁) • a = c`. -/
lemma jamEquiv_trans (o : OptionType) {a b c : Chain o Atom k}
    (hab : JamEquiv o a b) (hbc : JamEquiv o b c) : JamEquiv o a c := by
  obtain ⟨g₁, h₁⟩ := hab
  obtain ⟨g₂, h₂⟩ := hbc
  exact ⟨g₂ * g₁, by rw [← smul_smul, h₁, h₂]⟩

/-- **Lema 3.5 (`lem:equiv`)**: la relación `~` es de equivalencia. -/
theorem jamEquiv_equivalence (o : OptionType) :
    Equivalence (JamEquiv (Atom := Atom) (k := k) o) :=
  ⟨jamEquiv_refl o, jamEquiv_symm o, jamEquiv_trans o⟩

end ColumnarGSets
