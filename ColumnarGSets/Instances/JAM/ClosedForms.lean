module

public import ColumnarGSets.Instances.JAM.Instances
public import ColumnarGSets.Canonical.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# ClosedForms: numerical validation of Theorem 5.7 for `n = 2..8`

This module validates the paper's Theorem 5.7 (`thm:closed`) numerically:
the number of inequivalent PL `n`-layer configurations matches the paper's
closed forms, for `n = 2, 3, 4, 5, 6, 7, 8`.

## Main definitions

- `ChainJAM n := Core.Chain (Token Unit) 3 n`: the type of JAM chains of
  length `n`.
- `plRow`, `plChain`: the canonical PL row and chain, parameterized by the
  position of the `+0` token.
- `chainToList`: a chain serialized to a `List (Token Unit)` (used for
  `dedup`).
- `allFuns n`: the enumeration of `Fin n → Fin 3` (i.e., `3^n` functions),
  which is the set of valid PL chains of length `n`.
- `κJAM n c`: the canonical representative of `c`, using `κComputable`
  with `allElems` (the 12-element list).
- `numOrbitsPL n`: the number of distinct canonical forms of valid PL
  chains of length `n`, computed as the cardinality of the image of `κJAM`
  over `allFuns n`.

## Main results

- `numOrbitsPL 2 = 2`, `numOrbitsPL 3 = 4`, `numOrbitsPL 4 = 10`,
  `numOrbitsPL 5 = 25`, `numOrbitsPL 6 = 70`, `numOrbitsPL 7 = 196`,
  `numOrbitsPL 8 = 574`: the paper's Theorem 5.7 (PL case), verified
  numerically with `native_decide`.

## Implementation notes

**The encoding `chainToNatList`** is a crucial workaround. Direct
`List.dedup` on `List (Token Unit)` would require `DecidableEq (Token Unit)`,
which is a `deriving`-generated instance that `native_decide` cannot
resolve. By encoding each token as its `tokenUnitRank` (a `ℕ`),
`dedup` operates on `List ℕ`, which uses `DecidableEq ℕ` (native). See
ADR-0008 for the full rationale.

**The `allFuns` enumeration** is recursive and explicitly enumerates
`Fin n → Fin 3` as `3^n` functions. This is the canonical PL chain
enumeration: each function encodes the position of the `+0` token in each
row.

**`native_decide` for `n = 5..8`** requires `set_option maxRecDepth` and
the full build (`lake build ColumnarGSets columnar_gsets_main`), not just
`lake build ColumnarGSets`. See ADR-0005.

**The `n = 8` case** is the largest computed (574 classes, `3^8 = 6561`
chains, ~30 s of computation). `n ≥ 9` would require a more efficient
implementation (precomputation, or a faster serialization).

## References

- Paper §5, Theorem 5.7 (`thm:closed`, PL case).
- Paper §5, `tab:scalability` (scalability of the canonical filter).
- [ADR-0004](../../../docs/adr/0004-kappa-computable.md): `κComputable`.
- [ADR-0005](../../../docs/adr/0005-support-interpreter.md):
  `supportInterpreter := true` for `native_decide`.
- [ADR-0008](../../../docs/adr/0008-chain-to-nat-list.md): the
  `chainToNatList` encoding.
- Related: `Burnside/Enumeration.lean` (the algebraic version of
  Theorem 5.7, for the Burnside sum vs the closed form).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets

abbrev ChainJAM (n : ℕ) := Core.Chain (Token Unit) 3 n

abbrev plRow (e : Fin 3) : Fin 3 → Token Unit :=
  fun i => if i = e then .zero else .pos ()

abbrev plChain (n : ℕ) (f : Fin n → Fin 3) : ChainJAM n :=
  ⟨fun i => plRow (f i)⟩

abbrev chainToNatList (n : ℕ) (c : ChainJAM n) : List ℕ :=
  (List.finRange n).flatMap (fun i =>
    (List.finRange 3).map (fun j => tokenUnitRank (c.rows i j)))

abbrev allFuns : (n : ℕ) → List (Fin n → Fin 3)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
    (allFuns n).flatMap (fun f =>
      (List.finRange 3).map (fun k =>
        fun i : Fin (n + 1) =>
          if h : i.val < n then f ⟨i.val, h⟩ else k))

/-- The JAM canonical representative: `κComputable` applied to the
explicit 12-element list `allElems`. This is the computable `κ` used for
the numerical validation of Theorem 5.7, and is the specific instance
of ADR-0004 for the JAM group. -/
abbrev κJAM (n : ℕ) (c : ChainJAM n) : ChainJAM n :=
  Core.κComputable (A := Token Unit) (r := 3) (k := n)
    (P := JAMP) (K := JAMK) allElems c

/-- The number of inequivalent PL `n`-layer configurations, computed as
the number of distinct canonical forms of valid PL chains: enumerate the
`3^n` valid PL chains, apply `κJAM`, serialize to `List ℕ` (via
`chainToNatList`, ADR-0008), and count distinct values.

For `n = 2..8`, `numOrbitsPL n` matches the paper's Theorem 5.7 (PL case):
`2, 4, 10, 25, 70, 196, 574`. -/
abbrev numOrbitsPL (n : ℕ) : ℕ :=
  ((allFuns n).map (fun f => chainToNatList n (κJAM n (plChain n f)))).dedup.length

example : numOrbitsPL 2 = 2 := by native_decide
example : numOrbitsPL 3 = 4 := by native_decide
example : numOrbitsPL 4 = 10 := by native_decide
example : numOrbitsPL 5 = 25 := by native_decide
example : numOrbitsPL 6 = 70 := by native_decide
example : numOrbitsPL 7 = 196 := by native_decide
example : numOrbitsPL 8 = 574 := by native_decide

end ColumnarGSets.Instances.JAM
