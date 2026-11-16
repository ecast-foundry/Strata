module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Tactic
public import ColumnarGSets.Basic

/-!
# GroupAction: legacy group `G = S₃ × ℤ/2` and its action on chains

**Legacy status**: This module defines the JAM group `G = S₃ × ℤ/2` and
its action on `Basic.Chain o Atom k`. It is partially superseded by
`Core/Action.lean` (the general `MulAction (P × K) (Chain A r k)`) and
`Instances/JAM/Instances.lean` (the concrete `JAMK = Bool` and
`JAMP = S₃`). It is kept because the legacy files depend on it, and
because migration is pending ([ADR-0012](../../docs/adr/0012-legacy-migration-pending.md)).

## Main definitions

- `G := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)`: the JAM group.
- `card_G = 12`: the order of `G`.
- `Chain.flip`, `Chain.sign`, `Chain.rowSignInvolution`: the row/sign
  involutions.
- `Z2.action`: the `ℤ/2` action on chains.
- `MulAction (Equiv.Perm (Fin 3)) (Row Atom)` and
  `MulAction (Equiv.Perm (Fin 3)) (Chain o Atom k)`: the `S₃` action.
- `MulAction G (Chain o Atom k)`: the combined action.

## Main results

- `Z2.action_mul`: the `ℤ/2` action law.
- `Perm.smul_flip_comm`, `Perm.smul_sign_comm`,
  `Perm.smul_rowSignInvolution_comm`, `Perm.smul_z2_comm`: the `S₃` and
  `ℤ/2` actions commute.

## Implementation notes

**The `G` type uses `Multiplicative (ZMod 2)`**, not `Bool`. This is the
legacy choice, matching the paper's abstract notation. The concrete
computational side (`Instances/JAM/`, `Burnside/`) uses `Bool`, because
`ZMod 2` drags a `noncomputable` `Field` instance. See
[ADR-0001](../../docs/adr/0001-use-bool-for-jamk.md) for the full rationale.

**The `rowSignInvolution`** is the `f` of the paper's Definition 3.2:
`flip` for planar options, `sign ∘ flip` for buckled options. This is
what makes `G` a direct product `S₃ × ℤ/2` and not `S₃ × ℤ/2 × ℤ/2`
(see the paper's Remark 3.4).

**The commuting actions** (`Perm.smul_flip_comm`, etc.) are the formal
statement that the `S₃` and `ℤ/2` factors commute. This is what makes
`G = S₃ × ℤ/2` a direct product, and not a more complex semidirect
product.

## References

- Paper §3, Definition 3.2 (the group `G = S₃ × ℤ/2`).
- Paper §3, Lemma 3.2 (`lem:group`, `G ≅ S₃ × ℤ/2`).
- Paper §3, Remark 3.4 (`rem:buckled`, why `τ ∘ f` and not `f` alone).
- [ADR-0001](../../docs/adr/0001-use-bool-for-jamk.md): `JAMK = Bool` in
  the concrete instance.
- [ADR-0002](../../docs/adr/0002-planar-buckled-distinction.md): planar
  vs buckled.
- [ADR-0012](../../docs/adr/0012-legacy-migration-pending.md): migration
  plan.
- Related: `Core/Action.lean`, `Instances/JAM/Instances.lean`.
-/

@[expose] public section

namespace ColumnarGSets

variable {Atom : Type} {k : ℕ} {o : OptionType}

abbrev G : Type := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)

instance : Group G := inferInstance
instance : Fintype (Equiv.Perm (Fin 3)) := inferInstance
instance : Fintype (Multiplicative (ZMod 2)) :=
  Fintype.ofEquiv (ZMod 2) Multiplicative.toAdd
instance : Fintype G := inferInstance

/-- The JAM group `G = S₃ × ℤ/2` has order `12` (paper Lemma `lem:group`).

Computed as `|S₃| · |ℤ/2| = 6 · 2 = 12`, using
`Fintype.card_perm` for `|Equiv.Perm (Fin 3)|` and `ZMod.card` for
`|ZMod 2|`. -/
theorem card_G : Fintype.card G = 12 := by
  unfold G
  rw [Fintype.card_prod, Fintype.card_perm]
  have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [h2]
  norm_num

@[ext] lemma Chain.ext {c₁ c₂ : Chain o Atom k} (h : c₁.rows = c₂.rows) : c₁ = c₂ := by
  cases c₁; cases c₂
  exact congrArg Chain.mk h

instance : MulAction (Equiv.Perm (Fin 3)) (Row Atom) where
  smul π r := fun j => r (π.symm j)
  one_smul r := by funext j; rfl
  mul_smul π σ r := by funext j; rfl

def Chain.sign (c : Chain o Atom k) : Chain o Atom k :=
  ⟨fun i j => (c.rows i j).sign⟩

def Chain.flip (c : Chain o Atom k) : Chain o Atom k :=
  ⟨fun i => c.rows (Fin.rev i)⟩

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

def Z2.action (o : OptionType)
    (ε : Multiplicative (ZMod 2)) (c : Chain o Atom k) : Chain o Atom k :=
  if ε.toAdd = 0 then c else c.rowSignInvolution o

@[simp] lemma Z2.action_one (o : OptionType) (c : Chain o Atom k) :
    Z2.action o 1 c = c := by
  simp [Z2.action]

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
