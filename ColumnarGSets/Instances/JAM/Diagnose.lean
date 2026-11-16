module

public import ColumnarGSets.Instances.JAM.Instances
public import ColumnarGSets.Canonical.Computable

/-!
# Diagnose: diagnostic utilities for the JAM instance

This module is a scratchpad for diagnosing the `numOrbitsPL` computation
from `ClosedForms.lean`. It is not used by any other module (it is a leaf
in the import graph), and it is intended for interactive use only.

## Main definitions

- `allFuns 2`, `allFuns 3`, `allFuns 4`: enumerations of `Fin n → Fin 3`.
- `numOrbitsPL 2`, `numOrbitsPL 3`, `numOrbitsPL 4`: the orbit counts.

## Main results

None (this file only contains `#eval` commands, no theorems).

## Implementation notes

This file is a **development artifact**, not part of the formalization.
It can be deleted at any time without affecting the build. It is kept
because it is occasionally useful when debugging `numOrbitsPL` or
`chainToNatList`.

**This file is a development artifact.** It contains `#eval` commands
that execute at *check time*: both in the LSP and in `lake build` when
this module is reachable from a build target. It is intentionally
**not imported** by `ColumnarGSets.lean`, so `lake build ColumnarGSets
columnar_gsets_main` does not trigger it. To run it explicitly:

    lake env lean ColumnarGSets/Instances/JAM/Diagnose.lean

## References

- Related: `Instances/JAM/ClosedForms.lean` (the module being diagnosed).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

abbrev ChainJAM (n : ℕ) := Core.Chain (Token Unit) 3 n

def plRow (e : Fin 3) : Fin 3 → Token Unit :=
  fun i => if i = e then .zero else .pos ()

def plChain (n : ℕ) (f : Fin n → Fin 3) : ChainJAM n :=
  ⟨fun i => plRow (f i)⟩

def chainToList (n : ℕ) (c : ChainJAM n) : List (Token Unit) :=
  (List.finRange n).flatMap (fun i => (List.finRange 3).map (fun j => c.rows i j))

def allFuns : (n : ℕ) → List (Fin n → Fin 3)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
    (allFuns n).flatMap (fun f =>
      (List.finRange 3).map (fun k =>
        fun i : Fin (n + 1) =>
          if h : i.val < n then f ⟨i.val, h⟩ else k))

def κJAM (n : ℕ) (c : ChainJAM n) : ChainJAM n :=
  Core.κComputable (A := Token Unit) (r := 3) (k := n)
    (P := JAMP) (K := JAMK) allElems c

def numOrbitsPL (n : ℕ) : ℕ :=
  ((allFuns n).map (fun f => chainToList n (κJAM n (plChain n f)))).dedup.length

#eval (allFuns 2).length
#eval (allFuns 3).length
#eval (allFuns 4).length

#eval numOrbitsPL 2
#eval numOrbitsPL 3
#eval numOrbitsPL 4

end ColumnarGSets.Instances.JAM
