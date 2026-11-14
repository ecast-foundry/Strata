module

public import ColumnarGSets.Canonical.Computable
public import ColumnarGSets.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets

/-! ### Alfabeto JAM y grupo

  El alfabeto es `Token Unit`, el grupo es `P × K` con
  `P := Equiv.Perm (Fin 3)` y `K := Multiplicative (ZMod 2)`.
  `r := 3`. -/

/-- Alfabeto JAM: `Token Unit`. -/
abbrev JAMAlphabet := Token Unit

/-- `P`: permutaciones de `Fin 3` (columnas). -/
abbrev JAMP := Equiv.Perm (Fin 3)

/-- `K`: `Multiplicative (ZMod 2)` (filas/signo). -/
abbrev JAMK := Multiplicative (ZMod 2)

/-! ### Instancias base -/

/-- `LinearOrder (Token Unit)`: orden lexicográfico sobre constructores.

  Orden: `zero < pos < neg < fixed < pair` (por el orden de construcción).
  Dentro de cada constructor, `Unit` tiene un único elemento, así que
  el orden es trivial en esos subcasos. -/
def tokenUnitRank : Token Unit → ℕ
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

/-- `Fintype (JAMP × JAMK)`. -/
instance : Fintype (JAMP × JAMK) := inferInstance

/-- Acción de `P = Equiv.Perm (Fin 3)` sobre `Fin 3`: aplicación directa
  (la permutación actúa como permutación). -/
instance : MulAction JAMP (Fin 3) :=
  Equiv.Perm.applyMulAction (Fin 3)

/-- Acción de `K = Multiplicative (ZMod 2)` sobre `Fin k`:
  `1 ↦ Fin.rev` (invierte el orden de las filas). -/
def Z2.revFinSmul (c : JAMK) (i : Fin k) : Fin k :=
  if c = 1 then i else Fin.rev i

lemma Z2.revFinSmul_one (i : Fin k) : Z2.revFinSmul 1 i = i := by
  simp [Z2.revFinSmul]

lemma Z2.revFinSmul_mul (c d : JAMK) (i : Fin k) :
    Z2.revFinSmul (c * d) i = Z2.revFinSmul c (Z2.revFinSmul d i) := by
  fin_cases c <;> fin_cases d <;> simp [Z2.revFinSmul, Fin.rev_rev]

instance (k : ℕ) : MulAction JAMK (Fin k) where
  smul := Z2.revFinSmul
  one_smul := Z2.revFinSmul_one
  mul_smul := Z2.revFinSmul_mul

/-- Acción de `K = Multiplicative (ZMod 2)` sobre `Token Unit`: sign flip. -/
def Z2.signSmul (c : JAMK) (t : Token Unit) : Token Unit :=
  if c = 1 then t else t.sign

lemma Z2.signSmul_one (t : Token Unit) : Z2.signSmul 1 t = t := by
  simp [Z2.signSmul]

lemma Z2.signSmul_mul (c d : JAMK) (t : Token Unit) :
    Z2.signSmul (c * d) t = Z2.signSmul c (Z2.signSmul d t) := by
  fin_cases c <;> fin_cases d <;> simp [Z2.signSmul, Token.sign_sign]

instance : MulAction JAMK (Token Unit) where
  smul := Z2.signSmul
  one_smul := Z2.signSmul_one
  mul_smul := Z2.signSmul_mul

end ColumnarGSets.Instances.JAM
