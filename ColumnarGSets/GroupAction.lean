module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Tactic
public import ColumnarGSets.Basic

@[expose] public section

namespace ColumnarGSets

variable {Atom : Type} {k : ℕ} {o : OptionType}

/-- El grupo `G = S₃ × ℤ/2`. -/
abbrev G : Type := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)

instance : Group G := inferInstance
instance : Fintype (Equiv.Perm (Fin 3)) := inferInstance
instance : Fintype (Multiplicative (ZMod 2)) :=
  Fintype.ofEquiv (ZMod 2) Multiplicative.toAdd
instance : Fintype G := inferInstance

/-- `|G| = 12`. -/
theorem card_G : Fintype.card G = 12 := by
  unfold G
  rw [Fintype.card_prod, Fintype.card_perm]
  have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [h2]
  norm_num

/-- Lema de extensionalidad para `Chain`, registrado como `[ext]`. -/
@[ext] lemma Chain.ext {c₁ c₂ : Chain o Atom k} (h : c₁.rows = c₂.rows) : c₁ = c₂ := by
  cases c₁; cases c₂
  exact congrArg Chain.mk h

/-- Acción de `S₃` sobre filas por permutación de columnas. -/
instance : MulAction (Equiv.Perm (Fin 3)) (Row Atom) where
  smul π r := fun j => r (π.symm j)
  one_smul r := by funext j; rfl
  mul_smul π σ r := by funext j; rfl

/-- Sign flip on a row. -/
def Row.sign (r : Row Atom) : Row Atom := fun j => (r j).sign

/-- Sign flip on a chain. -/
def Chain.sign (c : Chain o Atom k) : Chain o Atom k :=
  ⟨fun i j => (c.rows i j).sign⟩

/-- Row reversal. -/
def Chain.flip (c : Chain o Atom k) : Chain o Atom k :=
  ⟨fun i => c.rows (Fin.rev i)⟩

/-- The row/sign involution `f` of Definition 3.2. -/
def Chain.rowSignInvolution (o : OptionType) (c : Chain o Atom k) : Chain o Atom k :=
  match o with
  | .planar => c.flip
  | .buckled => (c.flip).sign

@[simp] lemma Chain.flip_flip (c : Chain o Atom k) : c.flip.flip = c := by
  ext i j
  simp [Chain.flip, Fin.rev_rev]

@[simp] lemma Chain.sign_sign (c : Chain o Atom k) : c.sign.sign = c := by
  ext i j
  simp [Chain.sign]

@[simp] lemma Chain.flip_sign (c : Chain o Atom k) :
    c.flip.sign = c.sign.flip := by
  rfl

@[simp] lemma Chain.rowSignInvolution_involutive
    (o : OptionType) (c : Chain o Atom k) :
    (c.rowSignInvolution o).rowSignInvolution o = c := by
  cases o with
  | planar => simp [Chain.rowSignInvolution]
  | buckled => simp [Chain.rowSignInvolution]

/-- The Z/2 action on chains. -/
def Z2.action (o : OptionType)
    (ε : Multiplicative (ZMod 2)) (c : Chain o Atom k) : Chain o Atom k :=
  if ε.toAdd = 0 then c else c.rowSignInvolution o

@[simp] lemma Z2.action_one (o : OptionType) (c : Chain o Atom k) :
    Z2.action o 1 c = c := by
  simp [Z2.action]

/-- **Ley de acción del factor ℤ/2**. -/
lemma Z2.action_mul (o : OptionType)
    (ε₁ ε₂ : Multiplicative (ZMod 2)) (c : Chain o Atom k) :
    Z2.action o (ε₁ * ε₂) c = Z2.action o ε₁ (Z2.action o ε₂ c) := by
  unfold Z2.action
  have hmul : (ε₁ * ε₂).toAdd = ε₁.toAdd + ε₂.toAdd := rfl
  rw [hmul]
  by_cases h₁ : ε₁.toAdd = 0
  · simp [h₁]
  · by_cases h₂ : ε₂.toAdd = 0
    · simp [h₂]
    · have h12 : ε₁.toAdd + ε₂.toAdd = 0 := by
        have key : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x + y = 0 := by decide
        exact key _ _ h₁ h₂
      simp [h₁, h₂, h12]

/-- The S₃ action on chains by column permutation. -/
instance : MulAction (Equiv.Perm (Fin 3)) (Chain o Atom k) where
  smul π c := ⟨fun i j => c.rows i (π.symm j)⟩
  one_smul c := by
    ext i j
    rfl
  mul_smul π σ c := by
    ext i j
    show c.rows i ((Equiv.trans σ π).symm j) = c.rows i (σ.symm (π.symm j))
    rfl

@[simp] lemma Perm.smul_flip_comm
    (π : Equiv.Perm (Fin 3)) (c : Chain o Atom k) :
    π • c.flip = (π • c).flip := by
  rfl

@[simp] lemma Perm.smul_sign_comm
    (π : Equiv.Perm (Fin 3)) (c : Chain o Atom k) :
    π • c.sign = (π • c).sign := by
  rfl

@[simp] lemma Perm.smul_rowSignInvolution_comm
    (o : OptionType) (π : Equiv.Perm (Fin 3)) (c : Chain o Atom k) :
    π • c.rowSignInvolution o = (π • c).rowSignInvolution o := by
  cases o with
  | planar => rfl
  | buckled => rfl

@[simp] lemma Perm.smul_z2_comm
    (o : OptionType) (π : Equiv.Perm (Fin 3))
    (ε : Multiplicative (ZMod 2)) (c : Chain o Atom k) :
    π • Z2.action o ε c = Z2.action o ε (π • c) := by
  unfold Z2.action
  split_ifs with h
  · rfl
  · exact Perm.smul_rowSignInvolution_comm o π c

/-- The action of `G = S₃ × ℤ/2` on chains. -/
instance (o : OptionType) : MulAction G (Chain o Atom k) where
  smul g c := g.1 • Z2.action o g.2 c
  one_smul c := by
    show (1 : G).1 • Z2.action o (1 : G).2 c = c
    simp
  mul_smul g h c := by
    show (g * h).1 • Z2.action o (g * h).2 c
        = g.1 • Z2.action o g.2 (h.1 • Z2.action o h.2 c)
    show (g.1 * h.1) • Z2.action o (g.2 * h.2) c
        = g.1 • Z2.action o g.2 (h.1 • Z2.action o h.2 c)
    rw [Z2.action_mul, ← Perm.smul_z2_comm, ← mul_smul]

end ColumnarGSets
