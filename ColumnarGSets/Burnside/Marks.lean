module

public import ColumnarGSets.Burnside.SubgroupClasses
public import ColumnarGSets.Instances.JAM.ValidRows
public import ColumnarGSets.Instances.JAM.ClosedForms
public import ColumnarGSets.GroupAction
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

set_option maxRecDepth 100000

/-!
# Marks: fixed-point counts for the 4 binary JAM options

This module formalizes the paper's Table 4 (`tab:fixed`): the number of
fixed points `|Fix(g)|` for each of the 6 conjugacy classes of `G` and
each of the 4 binary JAM options (PL, BPL, BU, BBU), for `n = 2` and
`n = 3`.

## Main definitions

- `GBool := JAMP × JAMK`: the concrete JAM group (with `JAMK = Bool`).
- `repE_L, repV_L, repTau_L, repTauV_L, repOmega_L, repOmegaV_L`: the
  6 conjugacy class representatives, local `abbrev` versions of the
  global `rep*` from `SubgroupClasses.lean` (see ADR-0006 for the
  rationale).
- `mkRowL`, `tokenEqBool1`, `tokenEqBool2`, `chainEqBool1`,
  `chainEqBool2`, `allFunsQ`, `applyG'`, `signFn2`: local computable
  helpers, used to enumerate and compare chains without relying on
  non-computable Mathlib instances.
- `allFunsPL, allFunsBPL, allFunsBU, allFunsBBU`: enumerations of the
  valid chains for each option, for `n` arbitrary.
- `fixCountPL, fixCountBPL, fixCountBU, fixCountBBU`: the fixed-point
  counts `|Fix(g) ∩ X_n|` for each option, for `g` and `n` arbitrary.

## Main results

- **48 verifications of `tab:fixed`**: 4 options × 6 classes × 2 values
  of `n` (2 and 3), all proved by `native_decide`. Each verification is
  stated as an `example : fixCountX repY_L n = value`.

## Implementation notes

**The `_L` suffix** on the representatives (`repE_L`, etc.) indicates a
**local copy** of the global `repE` (from `SubgroupClasses.lean`). The
reason is that `native_decide` cannot access cross-module `def`s from its
`meta` context (see ADR-0006). The local copies are `abbrev`, which forces
inlining and makes `native_decide` work.

**The `applyG'` function** is a **manual, computable** version of the
group action, which avoids `MulAction` (which would drag in non-computable
instances). It takes a `signFn` parameter (trivial for PL/BPL, `Token.sign`
for BU/BBU), which allows the same `applyG'` to implement the planar and
buckled actions. See ADR-0002 for the planar/buckled distinction.

**The `signFn2` function** for BU/BBU is defined with an **inline `match`**
on the 5 constructors of `Token`, not via `Token.sign`. The reason is
that `Token.sign` is a `def` (not a native `match`), and `native_decide`
cannot access it. See ADR-0006.

**The 4 enumerations** `allFunsPL`, `allFunsBPL`, `allFunsBU`, `allFunsBBU`
are defined as `allFunsQ n q` for `q = 3, 6, 6, 12` respectively (the
`q` values are the cardinalities of the valid row sets, from
`Instances/JAM/ValidRows.lean`).

**The 48 verifications match the paper's `tab:fixed`** exactly. The
expected values are:
- PL: `e ↦ 3^n`, `v ↦ 3^⌈n/2⌉`, `τ ↦ 1`, `τv ↦ 3^⌈(n-1)/2⌉`,
  `ω ↦ 0`, `ωv ↦ 0`.
- BPL: `e ↦ 6^n`, `v ↦ 6^⌈n/2⌉`, `τ ↦ 0`, `τv ↦ 6^(n/2)` (n even) or 0
  (n odd), `ω ↦ 0`, `ωv ↦ 0`.
- BU: `e ↦ 6^n`, `v ↦ 6^(n/2)` (n even) or 0 (n odd), `τ ↦ 0`,
  `τv ↦ 6^(n/2)` (n even) or `2 · 6^((n-1)/2)` (n odd), `ω ↦ 0`,
  `ωv ↦ 0`.
- BBU: `e ↦ 12^n`, `v ↦ 12^(n/2)` (n even) or 0 (n odd), `τ ↦ 0`,
  `τv ↦ 12^(n/2)` (n even) or 0 (n odd), `ω ↦ 0`, `ωv ↦ 0`.

**The `n = 4` case** is feasible but not included in this module, to
keep the build time manageable. Extending to `n = 4` is a matter of
adding more `example` lines with `native_decide`.

## References

- Paper §5, Lemma 5.4 (`lem:fixed`).
- Paper §5, Table 4 (`tab:fixed`).
- [ADR-0002](../../../docs/adr/0002-planar-buckled-distinction.md): the
  planar/buckled distinction, implemented via `signFn2` vs trivial sign.
- [ADR-0006](../../../docs/adr/0006-local-abbrev-for-native-decide.md):
  the local `_L` abbreviations and the `signFn2` inline match.
- [ADR-0009](../../../docs/adr/0009-subgroup-classes-explicit.md): the
  explicit conjugacy classes.
- [ADR-0010](../../../docs/adr/0010-marks-tab-fixed.md): the numerical
  verification of `tab:fixed`.
- Related: `Burnside/SubgroupClasses.lean`, `Burnside/Enumeration.lean`.
-/

@[expose] public section

namespace ColumnarGSets.Burnside

open ColumnarGSets
open ColumnarGSets.Instances.JAM

abbrev mkRowL {A : Type} (a b c : Token A) : Fin 3 → Token A :=
  fun i => if i = 0 then a else if i = 1 then b else c

abbrev pIdL : Equiv.Perm (Fin 3) := 1
abbrev pSwap01L : Equiv.Perm (Fin 3) := Equiv.swap 0 1
abbrev pCycL : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2

abbrev GBool := JAMP × JAMK

abbrev repE_L : GBool := (pIdL, false)
abbrev repV_L : GBool := (pIdL, true)
abbrev repTau_L : GBool := (pSwap01L, false)
abbrev repTauV_L : GBool := (pSwap01L, true)
abbrev repOmega_L : GBool := (pCycL, false)
abbrev repOmegaV_L : GBool := (pCycL, true)

abbrev applyG' {A : Type}
    (signFn : JAMK → Token A → Token A)
    (g : GBool) (n : ℕ) (c : Core.Chain (Token A) 3 n) : Core.Chain (Token A) 3 n :=
  ⟨fun i j =>
    let σ := g.2
    let π := g.1
    let i' : Fin n := if σ = false then i else Fin.rev i
    let j' : Fin 3 := π.symm j
    signFn σ (c.rows i' j')⟩

abbrev tokenEqBool1 (a b : Token Unit) : Bool :=
  match a, b with
  | .zero, .zero => true
  | .pos (), .pos () => true
  | .neg (), .neg () => true
  | .fixed (), .fixed () => true
  | .pair () (), .pair () () => true
  | _, _ => false

abbrev tokenEqBool2 (a b : Token (Fin 2)) : Bool :=
  match a, b with
  | .zero, .zero => true
  | .pos i, .pos j => i == j
  | .neg i, .neg j => i == j
  | .fixed i, .fixed j => i == j
  | .pair i j, .pair i' j' => i == i' && j == j'
  | _, _ => false

abbrev chainEqBool1 (n : ℕ) (a b : Core.Chain (Token Unit) 3 n) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange 3).all (fun j => tokenEqBool1 (a.rows i j) (b.rows i j)))

abbrev chainEqBool2 (n : ℕ) (a b : Core.Chain (Token (Fin 2)) 3 n) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange 3).all (fun j => tokenEqBool2 (a.rows i j) (b.rows i j)))

abbrev allFunsQ : (n q : ℕ) → List (Fin n → Fin q)
  | 0, _ => [fun i => i.elim0]
  | n + 1, q =>
    (allFunsQ n q).flatMap (fun f =>
      (List.finRange q).map (fun k =>
        fun i : Fin (n + 1) =>
          if h : i.val < n then f ⟨i.val, h⟩ else k))

abbrev plRowOld (e : Fin 3) : Fin 3 → Token Unit :=
  fun i => if i = e then .zero else .pos ()

abbrev allFunsPL (n : ℕ) : List (Core.Chain (Token Unit) 3 n) :=
  (allFunsQ n 3).map (fun f => ⟨fun i => plRowOld (f i)⟩)

abbrev fixCountPL (g : GBool) (n : ℕ) : ℕ :=
  ((allFunsPL n).filter
    (fun c => chainEqBool1 n (applyG' (fun _ t => t) g n c) c)).length

abbrev bplRow (k : Fin 6) : Fin 3 → Token (Fin 2) :=
  if k = 0 then mkRowL .zero (.pos 0) (.pos 1)
  else if k = 1 then mkRowL .zero (.pos 1) (.pos 0)
  else if k = 2 then mkRowL (.pos 0) .zero (.pos 1)
  else if k = 3 then mkRowL (.pos 1) .zero (.pos 0)
  else if k = 4 then mkRowL (.pos 0) (.pos 1) .zero
  else mkRowL (.pos 1) (.pos 0) .zero

abbrev allFunsBPL (n : ℕ) : List (Core.Chain (Token (Fin 2)) 3 n) :=
  (allFunsQ n 6).map (fun f => ⟨fun i => bplRow (f i)⟩)

abbrev fixCountBPL (g : GBool) (n : ℕ) : ℕ :=
  ((allFunsBPL n).filter
    (fun c => chainEqBool2 n (applyG' (fun _ t => t) g n c) c)).length

abbrev buRow (k : Fin 6) : Fin 3 → Token (Fin 2) :=
  if k = 0 then mkRowL .zero (.pos 0) (.neg 0)
  else if k = 1 then mkRowL .zero (.neg 0) (.pos 0)
  else if k = 2 then mkRowL (.pos 0) .zero (.neg 0)
  else if k = 3 then mkRowL (.neg 0) .zero (.pos 0)
  else if k = 4 then mkRowL (.pos 0) (.neg 0) .zero
  else mkRowL (.neg 0) (.pos 0) .zero

abbrev allFunsBU (n : ℕ) : List (Core.Chain (Token (Fin 2)) 3 n) :=
  (allFunsQ n 6).map (fun f => ⟨fun i => buRow (f i)⟩)

abbrev signFn2 (c : JAMK) (t : Token (Fin 2)) : Token (Fin 2) :=
  if c = false then t
  else match t with
    | .zero => .zero
    | .pos i => .neg i
    | .neg i => .pos i
    | .fixed i => .fixed i
    | .pair i j => .pair j i

abbrev fixCountBU (g : GBool) (n : ℕ) : ℕ :=
  ((allFunsBU n).filter
    (fun c => chainEqBool2 n (applyG' signFn2 g n c) c)).length

abbrev bbuRow (k : Fin 12) : Fin 3 → Token (Fin 2) :=
  if k = 0 then mkRowL .zero (.pos 0) (.neg 1)
  else if k = 1 then mkRowL .zero (.neg 1) (.pos 0)
  else if k = 2 then mkRowL (.pos 0) .zero (.neg 1)
  else if k = 3 then mkRowL (.neg 1) .zero (.pos 0)
  else if k = 4 then mkRowL (.pos 0) (.neg 1) .zero
  else if k = 5 then mkRowL (.neg 1) (.pos 0) .zero
  else if k = 6 then mkRowL .zero (.neg 0) (.pos 1)
  else if k = 7 then mkRowL .zero (.pos 1) (.neg 0)
  else if k = 8 then mkRowL (.neg 0) .zero (.pos 1)
  else if k = 9 then mkRowL (.pos 1) .zero (.neg 0)
  else if k = 10 then mkRowL (.neg 0) (.pos 1) .zero
  else mkRowL (.pos 1) (.neg 0) .zero

abbrev allFunsBBU (n : ℕ) : List (Core.Chain (Token (Fin 2)) 3 n) :=
  (allFunsQ n 12).map (fun f => ⟨fun i => bbuRow (f i)⟩)

abbrev fixCountBBU (g : GBool) (n : ℕ) : ℕ :=
  ((allFunsBBU n).filter
    (fun c => chainEqBool2 n (applyG' signFn2 g n c) c)).length

example : fixCountPL repE_L 2 = 9 := by native_decide
example : fixCountPL repV_L 2 = 3 := by native_decide
example : fixCountPL repTau_L 2 = 1 := by native_decide
example : fixCountPL repTauV_L 2 = 3 := by native_decide
example : fixCountPL repOmega_L 2 = 0 := by native_decide
example : fixCountPL repOmegaV_L 2 = 0 := by native_decide

example : fixCountPL repE_L 3 = 27 := by native_decide
example : fixCountPL repV_L 3 = 9 := by native_decide
example : fixCountPL repTau_L 3 = 1 := by native_decide
example : fixCountPL repTauV_L 3 = 3 := by native_decide
example : fixCountPL repOmega_L 3 = 0 := by native_decide
example : fixCountPL repOmegaV_L 3 = 0 := by native_decide

example : fixCountBPL repE_L 2 = 36 := by native_decide
example : fixCountBPL repV_L 2 = 6 := by native_decide
example : fixCountBPL repTau_L 2 = 0 := by native_decide
example : fixCountBPL repTauV_L 2 = 6 := by native_decide
example : fixCountBPL repOmega_L 2 = 0 := by native_decide
example : fixCountBPL repOmegaV_L 2 = 0 := by native_decide

example : fixCountBPL repE_L 3 = 216 := by native_decide
example : fixCountBPL repV_L 3 = 36 := by native_decide
example : fixCountBPL repTau_L 3 = 0 := by native_decide
example : fixCountBPL repTauV_L 3 = 0 := by native_decide
example : fixCountBPL repOmega_L 3 = 0 := by native_decide
example : fixCountBPL repOmegaV_L 3 = 0 := by native_decide

example : fixCountBU repE_L 2 = 36 := by native_decide
example : fixCountBU repV_L 2 = 6 := by native_decide
example : fixCountBU repTau_L 2 = 0 := by native_decide
example : fixCountBU repTauV_L 2 = 6 := by native_decide
example : fixCountBU repOmega_L 2 = 0 := by native_decide
example : fixCountBU repOmegaV_L 2 = 0 := by native_decide

example : fixCountBU repE_L 3 = 216 := by native_decide
example : fixCountBU repV_L 3 = 0 := by native_decide
example : fixCountBU repTau_L 3 = 0 := by native_decide
example : fixCountBU repTauV_L 3 = 12 := by native_decide
example : fixCountBU repOmega_L 3 = 0 := by native_decide
example : fixCountBU repOmegaV_L 3 = 0 := by native_decide

example : fixCountBBU repE_L 2 = 144 := by native_decide
example : fixCountBBU repV_L 2 = 12 := by native_decide
example : fixCountBBU repTau_L 2 = 0 := by native_decide
example : fixCountBBU repTauV_L 2 = 12 := by native_decide
example : fixCountBBU repOmega_L 2 = 0 := by native_decide
example : fixCountBBU repOmegaV_L 2 = 0 := by native_decide

example : fixCountBBU repE_L 3 = 1728 := by native_decide
example : fixCountBBU repV_L 3 = 0 := by native_decide
example : fixCountBBU repTau_L 3 = 0 := by native_decide
example : fixCountBBU repTauV_L 3 = 0 := by native_decide
example : fixCountBBU repOmega_L 3 = 0 := by native_decide
example : fixCountBBU repOmegaV_L 3 = 0 := by native_decide

end ColumnarGSets.Burnside
