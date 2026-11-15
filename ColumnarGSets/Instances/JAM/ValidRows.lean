module

public import ColumnarGSets.Instances.JAM.Instances
public import ColumnarGSets.Core.Chain
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets

inductive BinaryOption where
  | PL  : BinaryOption
  | BPL : BinaryOption
  | BU  : BinaryOption
  | BBU : BinaryOption
  deriving DecidableEq, Repr

/-- `OptionType` (planar/buckled) asociada a cada opción.
  - PL (1): planar (solo flip).
  - BPL (2): planar (solo flip).
  - BU (3): buckled (flip + sign).
  - BBU (4): buckled (flip + sign). -/
def BinaryOption.toOptionType : BinaryOption → OptionType
  | .PL  => .planar
  | .BPL => .planar
  | .BU  => .buckled
  | .BBU => .buckled

def mkRow {A : Type} (a b c : Token A) : Fin 3 → Token A :=
  fun i => if i = 0 then a else if i = 1 then b else c

def validRowsPL : Finset (Fin 3 → Token Unit) :=
  {mkRow .zero (.pos ()) (.pos ()),
   mkRow (.pos ()) .zero (.pos ()),
   mkRow (.pos ()) (.pos ()) .zero}

def validRowsBPL : Finset (Fin 3 → Token (Fin 2)) :=
  {mkRow .zero (.pos 0) (.pos 1),
   mkRow .zero (.pos 1) (.pos 0),
   mkRow (.pos 0) .zero (.pos 1),
   mkRow (.pos 1) .zero (.pos 0),
   mkRow (.pos 0) (.pos 1) .zero,
   mkRow (.pos 1) (.pos 0) .zero}

def validRowsBU : Finset (Fin 3 → Token (Fin 2)) :=
  {mkRow .zero (.pos 0) (.neg 0),
   mkRow .zero (.neg 0) (.pos 0),
   mkRow (.pos 0) .zero (.neg 0),
   mkRow (.neg 0) .zero (.pos 0),
   mkRow (.pos 0) (.neg 0) .zero,
   mkRow (.neg 0) (.pos 0) .zero}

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

lemma card_validRowsPL : validRowsPL.card = 3 := by decide
lemma card_validRowsBPL : validRowsBPL.card = 6 := by decide
lemma card_validRowsBU : validRowsBU.card = 6 := by decide
lemma card_validRowsBBU : validRowsBBU.card = 12 := by decide

/-! ### Cadenas válidas BPL (planar), BU y BBU (buckled)

  **Corrección**: BPL es planar (solo flip), no buckled. -/

def ValidChainBPL (n : ℕ) (c : Chain .planar (Fin 2) n) : Prop :=
  ∀ i, c.rows i ∈ validRowsBPL

def ValidChainBU (n : ℕ) (c : Chain .buckled (Fin 2) n) : Prop :=
  ∀ i, c.rows i ∈ validRowsBU

def ValidChainBBU (n : ℕ) (c : Chain .buckled (Fin 2) n) : Prop :=
  ∀ i, c.rows i ∈ validRowsBBU

instance (n : ℕ) (c : Chain .planar (Fin 2) n) : Decidable (ValidChainBPL n c) := by
  unfold ValidChainBPL; infer_instance

instance (n : ℕ) (c : Chain .buckled (Fin 2) n) : Decidable (ValidChainBU n c) := by
  unfold ValidChainBU; infer_instance

instance (n : ℕ) (c : Chain .buckled (Fin 2) n) : Decidable (ValidChainBBU n c) := by
  unfold ValidChainBBU; infer_instance

abbrev XBPL (n : ℕ) := { c : Chain .planar (Fin 2) n // ValidChainBPL n c }
abbrev XBU (n : ℕ) := { c : Chain .buckled (Fin 2) n // ValidChainBU n c }
abbrev XBBU (n : ℕ) := { c : Chain .buckled (Fin 2) n // ValidChainBBU n c }

noncomputable instance (n : ℕ) : Fintype (XBPL n) := Subtype.fintype _
noncomputable instance (n : ℕ) : Fintype (XBU n) := Subtype.fintype _
noncomputable instance (n : ℕ) : Fintype (XBBU n) := Subtype.fintype _

noncomputable instance (n : ℕ) : DecidableEq (XBPL n) := Classical.decEq _
noncomputable instance (n : ℕ) : DecidableEq (XBU n) := Classical.decEq _
noncomputable instance (n : ℕ) : DecidableEq (XBBU n) := Classical.decEq _

end ColumnarGSets.Instances.JAM
