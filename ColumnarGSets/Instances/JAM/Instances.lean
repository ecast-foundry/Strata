module

public import ColumnarGSets.Canonical.Computable
public import ColumnarGSets.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets

/-! ### Alfabeto JAM y grupo -/

abbrev JAMAlphabet := Token Unit
abbrev JAMP := Equiv.Perm (Fin 3)
abbrev JAMK := Bool

instance : Group Bool where
  mul := Bool.xor
  one := false
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul_cancel := fun a => by cases a <;> rfl

/-! ### Instancias base -/

abbrev tokenUnitRank : Token Unit → ℕ
  | .zero => 0
  | .pos _ => 1
  | .neg _ => 2
  | .fixed _ => 3
  | .pair _ _ => 4

lemma tokenUnitRank_injective :
    Function.Injective (tokenUnitRank : Token Unit → ℕ) := by
  intro a b h
  cases a <;> cases b <;> simp_all [tokenUnitRank]

instance : LinearOrder (Token Unit) :=
  LinearOrder.lift' tokenUnitRank tokenUnitRank_injective

instance : Fintype (JAMP × JAMK) := inferInstance

instance : MulAction JAMP (Fin 3) :=
  Equiv.Perm.applyMulAction (Fin 3)

/-! ### Acción de `K = Bool` sobre `Fin k` (PL: flipea filas) -/

abbrev Z2.revFinSmul (c : JAMK) (i : Fin k) : Fin k :=
  if c = false then i else Fin.rev i

lemma Z2.revFinSmul_one (i : Fin k) : Z2.revFinSmul false i = i := by
  show (if (false : Bool) = false then i else Fin.rev i) = i
  rw [ite_eq_left rfl]

lemma Z2.revFinSmul_mul (c d : JAMK) (i : Fin k) :
    Z2.revFinSmul (c * d) i = Z2.revFinSmul c (Z2.revFinSmul d i) := by
  cases c <;> cases d <;> simp [Z2.revFinSmul, Fin.rev_rev]

instance (k : ℕ) : MulAction JAMK (Fin k) where
  smul := Z2.revFinSmul
  one_smul := Z2.revFinSmul_one
  mul_smul := Z2.revFinSmul_mul

/-! ### Acción de `K` sobre `Token Unit` para PL: **trivial**

  **PL vs BU**: para PL, `K` solo flipea filas. El sign flip es específico
  de BU y requiere una instancia alternativa. -/

abbrev Z2.plSmul (_c : JAMK) (t : Token Unit) : Token Unit := t

lemma Z2.plSmul_one (t : Token Unit) : Z2.plSmul false t = t := rfl

lemma Z2.plSmul_mul (_c d : JAMK) (t : Token Unit) :
    Z2.plSmul (_c * d) t = Z2.plSmul _c (Z2.plSmul d t) := rfl

instance : MulAction JAMK (Token Unit) where
  smul := Z2.plSmul
  one_smul := Z2.plSmul_one
  mul_smul := Z2.plSmul_mul

/-! ### Enumeración explícita de `JAMP × JAMK` (12 elementos) -/

abbrev allPerms : List (Equiv.Perm (Fin 3)) :=
  [1,
   Equiv.swap 0 1,
   Equiv.swap 0 2,
   Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 0 2,
   Equiv.swap 0 2 * Equiv.swap 0 1]

abbrev allZ2 : List JAMK :=
  [false, true]

abbrev allElems : List (JAMP × JAMK) :=
  allPerms.flatMap (fun π => allZ2.map (fun σ => (π, σ)))

lemma one_mem_allElems : ((1 : JAMP), false) ∈ allElems := by
  unfold allElems allPerms allZ2
  simp

lemma allElems_length : allElems.length = 12 := by
  unfold allElems allPerms allZ2
  simp

end ColumnarGSets.Instances.JAM
