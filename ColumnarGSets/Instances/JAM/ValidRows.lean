module

public import ColumnarGSets.Instances.JAM.Instances
public import ColumnarGSets.Core.Chain
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# ValidRows: valid single-layer rows for the 4 binary JAM options

This module defines the valid single-layer rows for the four binary JAM
options (PL, BPL, BU, BBU), as specified in the paper's §3 (options 1–4)
and Appendix A (options 5–8, pending). Each option corresponds to a
different choice of token alphabet and validity constraint.

## Main definitions

- `BinaryOption`: the 4 binary options (`PL`, `BPL`, `BU`, `BBU`).
- `BinaryOption.toOptionType`: the `OptionType` (planar/buckled) associated
  with each option.
- `mkRow {A} (a b c : Token A) : Fin 3 → Token A`: a helper to build a
  row from 3 tokens.
- `validRowsPL`, `validRowsBPL`, `validRowsBU`, `validRowsBBU`: the sets
  of valid rows for each option, as `Finset (Fin 3 → Token ...)`.
- `ValidChainBPL`, `ValidChainBU`, `ValidChainBBU`: the predicates "all
  rows of `c` are valid for option X".
- `XBPL`, `XBU`, `XBBU`: the subtypes of valid chains for each option.

## Main results

- `card_validRowsPL`, `card_validRowsBPL`, `card_validRowsBU`,
  `card_validRowsBBU`: the cardinalities of the valid row sets (3, 6, 6,
  12 respectively).

## Implementation notes

**The cardinalities** match the paper's `q` values:
- PL: `q = 3` (permutations of `[+0, +j, +j]`).
- BPL: `q = 6` (permutations of `[+0, +j, +k]`).
- BU: `q = 6` (permutations of `[+0, +j, -j]`).
- BBU: `q = 12` (permutations of `[+0, +j, -k]` and `[+0, -j, +k]`).

**The `OptionType` associated with each option**:
- PL: `.planar` (only row flip, no sign flip).
- BPL: `.planar` (only row flip, no sign flip).
- BU: `.buckled` (row flip + sign flip).
- BBU: `.buckled` (row flip + sign flip).

This is a key point: BPL is *planar*, not buckled. The paper's §3
classifies BPL as planar-type, because the `ℤ/2` factor only flips the
row order (the token content `{+j, +k}` is preserved under flip). See
ADR-0002 for the full rationale.

**The `Decidable` instances** for `ValidChain*` are constructed via
`infer_instance` on the underlying `∀ i, c.rows i ∈ validRows*`, which is
decidable because `validRows*` is a `Finset` and `Token` has `DecidableEq`.
This is what enables `Subtype.fintype` for `XBPL`, `XBU`, `XBBU`.

**The `card_XBPL`, `card_XBU`, `card_XBBU` lemmas are pending**: they
require a bijection with `Fin n → Fin q` (where `q` is the number of valid
rows). This is analogous to `card_XPL` in `Valid.lean`, and is documented
as debt in §7 of the main README.

## References

- Paper §3, Table 1 (the four binary options and their single-layer rows).
- Paper §3, `subsec:jam-columnar` (the JAM instantiation).
- Paper Appendix A (the eight canonical options, of which 1–4 are here).
- [ADR-0002](../../../docs/adr/0002-planar-buckled-distinction.md): the
  planar/buckled distinction.
- Related: `Instances/JAM/Instances.lean` (the action on tokens),
  `Burnside/Marks.lean` (the fixed-point computations, which depend on
  the valid rows).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets

inductive BinaryOption where
  | PL  : BinaryOption
  | BPL : BinaryOption
  | BU  : BinaryOption
  | BBU : BinaryOption
  deriving DecidableEq, Repr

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

/-- The PL valid-row set has cardinality `q = 3` (paper Table 1, option 1).
This is the `q` used in the PL closed form of Theorem 5.7. -/
lemma card_validRowsPL : validRowsPL.card = 3 := by decide

/-- The BPL valid-row set has cardinality `q = 6` (paper Table 1, option 2). -/
lemma card_validRowsBPL : validRowsBPL.card = 6 := by decide

/-- The BU valid-row set has cardinality `q = 6` (paper Table 1, option 3). -/
lemma card_validRowsBU : validRowsBU.card = 6 := by decide

/-- The BBU valid-row set has cardinality `q = 12` (paper Table 1, option 4). -/
lemma card_validRowsBBU : validRowsBBU.card = 12 := by decide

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
