module

public import ColumnarGSets.Instances.JAM.Instances
public import ColumnarGSets.Core.Chain
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets

/-! ### Opciones canónicas binarias (paper: opciones 1-4) -/

inductive BinaryOption where
  | PL  : BinaryOption  -- option 1
  | BPL : BinaryOption  -- option 2
  | BU  : BinaryOption  -- option 3
  | BBU : BinaryOption  -- option 4
  deriving DecidableEq, Repr

/-- `OptionType` (planar/buckled) asociada a cada opción. -/
def BinaryOption.toOptionType : BinaryOption → OptionType
  | .PL  => .planar
  | .BPL => .buckled
  | .BU  => .buckled
  | .BBU => .buckled

/-! ### Helper: construir una fila a partir de 3 tokens -/

def mkRow {A : Type} (a b c : Token A) : Fin 3 → Token A :=
  fun i => if i = 0 then a else if i = 1 then b else c

/-! ### Filas válidas por opción -/

/-- PL: permutaciones de `[+0, +j, +j]`. -/
def validRowsPL : Finset (Fin 3 → Token Unit) :=
  {mkRow .zero (.pos ()) (.pos ()),
   mkRow (.pos ()) .zero (.pos ()),
   mkRow (.pos ()) (.pos ()) .zero}

/-- BPL: permutaciones de `[+0, +j, +k]`. -/
def validRowsBPL : Finset (Fin 3 → Token (Fin 2)) :=
  {mkRow .zero (.pos 0) (.pos 1),
   mkRow .zero (.pos 1) (.pos 0),
   mkRow (.pos 0) .zero (.pos 1),
   mkRow (.pos 1) .zero (.pos 0),
   mkRow (.pos 0) (.pos 1) .zero,
   mkRow (.pos 1) (.pos 0) .zero}

/-- BU: permutaciones de `[+0, +j, -j]`. -/
def validRowsBU : Finset (Fin 3 → Token (Fin 2)) :=
  {mkRow .zero (.pos 0) (.neg 0),
   mkRow .zero (.neg 0) (.pos 0),
   mkRow (.pos 0) .zero (.neg 0),
   mkRow (.neg 0) .zero (.pos 0),
   mkRow (.pos 0) (.neg 0) .zero,
   mkRow (.neg 0) (.pos 0) .zero}

/-- BBU: permutaciones de `[+0, +j, -k]` y `[+0, -j, +k]`. -/
def validRowsBBU : Finset (Fin 3 → Token (Fin 2)) :=
  {mkRow .zero (.pos 0) (.neg 1),
   mkRow .zero (.neg 1) (.pos 0),
   mkRow (.pos 0) .zero (.neg 1),
   mkRow (.neg 1) .zero (.pos 0),
   mkRow (.pos 0) (.neg 1) .zero,
   mkRow (.neg 1) (.pos 0) .zero,
   mkRow .zero (.neg 0) (.pos 1),
   mkRow .zero (.pos 1) (.neg 0),
   mkRow (.neg 0) .zero (.pos 1),
   mkRow (.pos 1) .zero (.neg 0),
   mkRow (.neg 0) (.pos 1) .zero,
   mkRow (.pos 1) (.neg 0) .zero}

/-! ### Cardinalidades de filas válidas -/

lemma card_validRowsPL : validRowsPL.card = 3 := by decide
lemma card_validRowsBPL : validRowsBPL.card = 6 := by decide
lemma card_validRowsBU : validRowsBU.card = 6 := by decide
lemma card_validRowsBBU : validRowsBBU.card = 12 := by decide

/-! ### Cadenas válidas para BPL, BU, BBU

  **Nota**: `ValidChainPL` ya está definido en `Valid.lean`, y `XPL` con él.
  Aquí añadimos las versiones para BPL, BU, BBU. -/

def ValidChainBPL (n : ℕ) (c : Chain .buckled (Fin 2) n) : Prop :=
  ∀ i, c.rows i ∈ validRowsBPL

def ValidChainBU (n : ℕ) (c : Chain .buckled (Fin 2) n) : Prop :=
  ∀ i, c.rows i ∈ validRowsBU

def ValidChainBBU (n : ℕ) (c : Chain .buckled (Fin 2) n) : Prop :=
  ∀ i, c.rows i ∈ validRowsBBU

/-! ### Instancias `Decidable` para las validaciones -/

instance (n : ℕ) (c : Chain .buckled (Fin 2) n) : Decidable (ValidChainBPL n c) := by
  unfold ValidChainBPL
  infer_instance

instance (n : ℕ) (c : Chain .buckled (Fin 2) n) : Decidable (ValidChainBU n c) := by
  unfold ValidChainBU
  infer_instance

instance (n : ℕ) (c : Chain .buckled (Fin 2) n) : Decidable (ValidChainBBU n c) := by
  unfold ValidChainBBU
  infer_instance

/-! ### Conjuntos `X_n` para BPL, BU, BBU -/

abbrev XBPL (n : ℕ) := { c : Chain .buckled (Fin 2) n // ValidChainBPL n c }
abbrev XBU (n : ℕ) := { c : Chain .buckled (Fin 2) n // ValidChainBU n c }
abbrev XBBU (n : ℕ) := { c : Chain .buckled (Fin 2) n // ValidChainBBU n c }

noncomputable instance (n : ℕ) : Fintype (XBPL n) := Subtype.fintype _
noncomputable instance (n : ℕ) : Fintype (XBU n) := Subtype.fintype _
noncomputable instance (n : ℕ) : Fintype (XBBU n) := Subtype.fintype _

noncomputable instance (n : ℕ) : DecidableEq (XBPL n) := Classical.decEq _
noncomputable instance (n : ℕ) : DecidableEq (XBU n) := Classical.decEq _
noncomputable instance (n : ℕ) : DecidableEq (XBBU n) := Classical.decEq _

/-! ### Cardinalidades de `X_n` (deuda documentada)

  **Pendiente**: `card_XBPL n = 6^n`, `card_XBU n = 6^n`, `card_XBBU n = 12^n`.

  Requiere biyección con `(Fin n → Fin q)` donde `q` es el número de filas
  válidas (6, 6, 12). Análoga a `card_XPL` en `Valid.lean`.

  Deuda documentada, no bloquea el Paso 1 (clases de conjugación). -/

end ColumnarGSets.Instances.JAM
