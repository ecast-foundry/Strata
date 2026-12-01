module

public import ColumnarGSets.Instances.Rectangle.Subgroups
public import ColumnarGSets.Instances.Rectangle.NonIso

/-!
# Orbit types of the rectangular options: which symmetries occur, and how often

Every orbit of a finite `G`-set has a **type**: the subgroup `Wᵢ` its
stabilizers equal (`G = D₂ × ℤ/2` is abelian, so there is no conjugation).
Physically, the type of a stacking is its **full symmetry group**. With
`aᵢ(n)` the number of `n`-layer stackings of type `Wᵢ`, the Burnside-ring
identity `β_{X_n}(Wⱼ) = Σᵢ aᵢ(n) · M(G/Wᵢ, Wⱼ)` (`rect_marks_system`) and the
marks of every `Wⱼ` on `X_n` (from finite row data, `marks_*`) determine all
the `aᵢ(n)`, for every `n`.

## Index of the 16 subgroups (`rectRep`)

- `W0` = W₀ = 1
- `W1` = ⟨(1,v)⟩
- `W2` = ⟨(r²,1)⟩
- `W3` = ⟨(r²,v)⟩
- `W4` = ⟨(s r¹,1)⟩
- `W5` = ⟨(s r¹,v)⟩
- `W6` = ⟨(s r³,1)⟩
- `W7` = ⟨(s r³,v)⟩
- `W8` = ⟨(1,v),(r²,1)⟩
- `W9` = ⟨(1,v),(s r¹,1)⟩
- `W10` = D₂ × 1
- `W11` = ⟨(r²,v),(s r³,1)⟩
- `W12` = ⟨(r²,v),(s r¹,1)⟩
- `W13` = ⟨(s r¹,v),(s r³,v)⟩
- `W14` = ⟨(1,v),(s r³,1)⟩
- `W15` = G

## Results (`n ≥ 2`)

**Planar options.** Every stacking keeps the in-plane symmetry `m` that fixes
the option's rows: `m = (s r³, 1)` (long edge), `(s r¹, 1)` (short edge),
`(r², 1)` (diagonal). Only three types occur: `⟨m⟩` (no more symmetry),
`⟨m, (1, v)⟩` (also invariant under flipping the stack: palindromes) and a
third one containing `m` and a flip combined with an in-plane operation,
which occurs only for even `n`:

| option | `⟨m⟩` | `⟨m, v⟩` | third type (even `n`) |
|---|---|---|---|
| long edge | `W6` | `W14` | `W11 = ⟨(r², v), m⟩` |
| short edge | `W4` | `W9` | `W12 = ⟨(r², v), m⟩` |
| diagonal | `W2` | `W8` | `W13 = ⟨(s r¹, v), (s r³, v)⟩` |

with `2 a(⟨m, v⟩) = 2^(n/2) · 2^(n%2)`, `2 a(third) = 2^(n/2) · 0^(n%2)` and
`4 a(⟨m⟩) + 2 a(⟨m, v⟩) + 2 a(third) = 2ⁿ`.

**Buckled options.** No in-plane symmetry other than `1` fixes a buckled
row, so every symmetric stacking is symmetric under a *flip*: the types are
`W0` (no symmetry: most stackings) and the four groups `⟨(p, v)⟩` of order 2.
For even `n` all four occur equally often (`4 a = 4^(n/2)`), and the three
options have identical type counts (consistent with their isomorphism,
`Instances/Rectangle/NonIso.lean`). For odd `n` only the option's own flip
occurs: `(s r³, v)` (long), `(s r¹, v)` (short), `(r², v)` (diagonal), with
`4 a = 4^(n/2) · 4`. In all cases `8 a(W0) + 4 Σ a(order 2) = 4ⁿ`.

## Main results

- `rect_marks_system`: the Burnside-ring identity for any finite `G`-set.
- `marks_longP`, …, `marks_diagB`: the marks of the 16 subgroups on `X_n`,
  for every `n`, from the row triples (`rowTriple_*`).
- **`types_longP`**, …, **`types_diagB`**: the multiplicities of every type,
  for every `n ≥ 2`.

## References

- Paper §5.1–5.2, `rem:usci-cf`; `Instances/JAM/OrbitTypes.lean` (the JAM
  analogue); `Alphabets/OrbitTypes.lean`, `Alphabets/FlipMarks.lean` (the
  generic tools).
-/

@[expose] public section

namespace ColumnarGSets.Instances.Rectangle

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets MulAction
open Pointwise

/-! ## The Burnside-ring identity -/

section System

variable (X : Type) [MulAction GR X] [Finite X]

/-- The number of orbits of `X` of type `Wᵢ`. -/
noncomputable abbrev rectMult (i : Fin 16) : ℕ := classMult X RectU rect_subgroup_classification i

/-- **The Burnside-ring identity**: `β_X(Wⱼ) = Σᵢ aᵢ(X) · M(G/Wᵢ, Wⱼ)`. -/
theorem rect_marks_system (j : Fin 16) :
    mark (RectU j) X = ∑ i, rectMult X i * rectMarkTable i j :=
  marks_system_of_table X rectRep stabilizer_rectModel rectMarkTable mark_rectModel j

end System

/-! ## The six options as `G`-sets over `GR` -/

instance (n : ℕ) : MulAction GR (longP.chains n) := inferInstanceAs (MulAction (rectPlanar Unit).G _)
instance (n : ℕ) : MulAction GR (shortP.chains n) := inferInstanceAs (MulAction (rectPlanar Unit).G _)
instance (n : ℕ) : MulAction GR (diagP.chains n) := inferInstanceAs (MulAction (rectPlanar Unit).G _)

/-! ## Row triples and marks on chains

Each entry is `(Wᵢ keeps the layers?, β_R(Wᵢ), β_R(Wᵢ ∩ G⁺))`. -/

/-- Row triples of the longP option. -/
def tableLongP : List (Bool × ℕ × ℕ) :=
  [(true, 2, 2), (false, 2, 2), (true, 0, 0), (false, 0, 2), (true, 0, 0), (false, 0, 2), (true, 2, 2), (false, 2, 2), (false, 0, 0), (false, 0, 0), (true, 0, 0), (false, 0, 2), (false, 0, 0), (false, 0, 0), (false, 2, 2), (false, 0, 0)]

/-- Row triples of the shortP option. -/
def tableShortP : List (Bool × ℕ × ℕ) :=
  [(true, 2, 2), (false, 2, 2), (true, 0, 0), (false, 0, 2), (true, 2, 2), (false, 2, 2), (true, 0, 0), (false, 0, 2), (false, 0, 0), (false, 2, 2), (true, 0, 0), (false, 0, 0), (false, 0, 2), (false, 0, 0), (false, 0, 0), (false, 0, 0)]

/-- Row triples of the diagP option. -/
def tableDiagP : List (Bool × ℕ × ℕ) :=
  [(true, 2, 2), (false, 2, 2), (true, 2, 2), (false, 2, 2), (true, 0, 0), (false, 0, 2), (true, 0, 0), (false, 0, 2), (false, 2, 2), (false, 0, 0), (true, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 2), (false, 0, 0), (false, 0, 0)]

/-- Row triples of the longB option. -/
def tableLongB : List (Bool × ℕ × ℕ) :=
  [(true, 4, 4), (false, 0, 4), (true, 0, 0), (false, 0, 4), (true, 0, 0), (false, 0, 4), (true, 0, 0), (false, 4, 4), (false, 0, 0), (false, 0, 0), (true, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0)]

/-- Row triples of the shortB option. -/
def tableShortB : List (Bool × ℕ × ℕ) :=
  [(true, 4, 4), (false, 0, 4), (true, 0, 0), (false, 0, 4), (true, 0, 0), (false, 4, 4), (true, 0, 0), (false, 0, 4), (false, 0, 0), (false, 0, 0), (true, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0)]

/-- Row triples of the diagB option. -/
def tableDiagB : List (Bool × ℕ × ℕ) :=
  [(true, 4, 4), (false, 0, 4), (true, 0, 0), (false, 4, 4), (true, 0, 0), (false, 0, 4), (true, 0, 0), (false, 0, 4), (false, 0, 0), (false, 0, 0), (true, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0)]

theorem rowTriple_longP : ∀ j : Fin 16,
    rowTripleOf longP (rectRep j : Finset (rectPlanar Unit).G) = tableLongP.getD j (false, 0, 0) := fun j =>
  (rowTripleOf_eq_orbit longP base_longP ((rectPlanar Unit).mem_generated_single base_longP) _).trans
    (by revert j; decide +kernel)

theorem rowTriple_shortP : ∀ j : Fin 16,
    rowTripleOf shortP (rectRep j : Finset (rectPlanar Unit).G) = tableShortP.getD j (false, 0, 0) := fun j =>
  (rowTripleOf_eq_orbit shortP base_shortP ((rectPlanar Unit).mem_generated_single base_shortP) _).trans
    (by revert j; decide +kernel)

theorem rowTriple_diagP : ∀ j : Fin 16,
    rowTripleOf diagP (rectRep j : Finset (rectPlanar Unit).G) = tableDiagP.getD j (false, 0, 0) := fun j =>
  (rowTripleOf_eq_orbit diagP base_diagP ((rectPlanar Unit).mem_generated_single base_diagP) _).trans
    (by revert j; decide +kernel)

theorem rowTriple_longB : ∀ j : Fin 16,
    rowTripleOf longB (rectRep j : Finset (rectBuckled Unit).G) = tableLongB.getD j (false, 0, 0) := fun j =>
  (rowTripleOf_eq_orbit longB base_longB ((rectBuckled Unit).mem_generated_single base_longB) _).trans
    (by revert j; decide +kernel)

theorem rowTriple_shortB : ∀ j : Fin 16,
    rowTripleOf shortB (rectRep j : Finset (rectBuckled Unit).G) = tableShortB.getD j (false, 0, 0) := fun j =>
  (rowTripleOf_eq_orbit shortB base_shortB ((rectBuckled Unit).mem_generated_single base_shortB) _).trans
    (by revert j; decide +kernel)

theorem rowTriple_diagB : ∀ j : Fin 16,
    rowTripleOf diagB (rectRep j : Finset (rectBuckled Unit).G) = tableDiagB.getD j (false, 0, 0) := fun j =>
  (rowTripleOf_eq_orbit diagB base_diagB ((rectBuckled Unit).mem_generated_single base_diagB) _).trans
    (by revert j; decide +kernel)

theorem marks_longP (j : Fin 16) (n : ℕ) :
    mark (RectU j) (longP.chains n) = chainMarkOf (tableLongP.getD j (false, 0, 0)) n :=
  (mark_chains_flip (F := rectPlanar Unit) longP (RectU j) (rectRep j) (fun _ => Iff.rfl) n).trans
    (by rw [rowTriple_longP])

theorem marks_shortP (j : Fin 16) (n : ℕ) :
    mark (RectU j) (shortP.chains n) = chainMarkOf (tableShortP.getD j (false, 0, 0)) n :=
  (mark_chains_flip (F := rectPlanar Unit) shortP (RectU j) (rectRep j) (fun _ => Iff.rfl) n).trans
    (by rw [rowTriple_shortP])

theorem marks_diagP (j : Fin 16) (n : ℕ) :
    mark (RectU j) (diagP.chains n) = chainMarkOf (tableDiagP.getD j (false, 0, 0)) n :=
  (mark_chains_flip (F := rectPlanar Unit) diagP (RectU j) (rectRep j) (fun _ => Iff.rfl) n).trans
    (by rw [rowTriple_diagP])

theorem marks_longB (j : Fin 16) (n : ℕ) :
    mark (RectU j) (longB.chains n) = chainMarkOf (tableLongB.getD j (false, 0, 0)) n :=
  (mark_chains_flip (F := rectBuckled Unit) longB (RectU j) (rectRep j) (fun _ => Iff.rfl) n).trans
    (by rw [rowTriple_longB])

theorem marks_shortB (j : Fin 16) (n : ℕ) :
    mark (RectU j) (shortB.chains n) = chainMarkOf (tableShortB.getD j (false, 0, 0)) n :=
  (mark_chains_flip (F := rectBuckled Unit) shortB (RectU j) (rectRep j) (fun _ => Iff.rfl) n).trans
    (by rw [rowTriple_shortB])

theorem marks_diagB (j : Fin 16) (n : ℕ) :
    mark (RectU j) (diagB.chains n) = chainMarkOf (tableDiagB.getD j (false, 0, 0)) n :=
  (mark_chains_flip (F := rectBuckled Unit) diagB (RectU j) (rectRep j) (fun _ => Iff.rfl) n).trans
    (by rw [rowTriple_diagB])

/-! ## Types for every `n` -/

section Types

variable (n : ℕ) (hn : 2 ≤ n)
include hn

lemma zpow_n : (0 : ℕ) ^ n = 0 := zero_pow (by omega)
lemma zpow_half : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)

set_option maxHeartbeats 1000000 in
/-- **Types of the longP option** (`n ≥ 2`): only `W6`, `W14`, `W11` occur. -/
theorem types_longP :
    let a := rectMult (longP.chains n)
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧ a 10 = 0 ∧ a 12 = 0 ∧ a 13 = 0 ∧ a 15 = 0 ∧
    2 * a 14 = 2 ^ (n / 2) * 2 ^ (n % 2) ∧ 2 * a 11 = 2 ^ (n / 2) * 0 ^ (n % 2) ∧
    4 * a 6 + 2 * a 14 + 2 * a 11 = 2 ^ n := by
  intro a
  have e : ∀ j : Fin 16, chainMarkOf (tableLongP.getD j (false, 0, 0)) n = ∑ i, a i * rectMarkTable i j :=
    fun j => (marks_longP j n).symm.trans (rect_marks_system _ j)
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
  have e10 := e 10; have e11 := e 11; have e12 := e 12; have e13 := e 13; have e14 := e 14
  have e15 := e 15
  simp [Fin.sum_univ_succ, rectMarkTable, rectMarkTableList, chainMarkOf, tableLongP,
    zpow_n n hn, zpow_half n hn] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  clear_value a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 1000000 in
/-- **Types of the shortP option** (`n ≥ 2`): only `W4`, `W9`, `W12` occur. -/
theorem types_shortP :
    let a := rectMult (shortP.chains n)
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 10 = 0 ∧ a 11 = 0 ∧ a 13 = 0 ∧ a 14 = 0 ∧ a 15 = 0 ∧
    2 * a 9 = 2 ^ (n / 2) * 2 ^ (n % 2) ∧ 2 * a 12 = 2 ^ (n / 2) * 0 ^ (n % 2) ∧
    4 * a 4 + 2 * a 9 + 2 * a 12 = 2 ^ n := by
  intro a
  have e : ∀ j : Fin 16, chainMarkOf (tableShortP.getD j (false, 0, 0)) n = ∑ i, a i * rectMarkTable i j :=
    fun j => (marks_shortP j n).symm.trans (rect_marks_system _ j)
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
  have e10 := e 10; have e11 := e 11; have e12 := e 12; have e13 := e 13; have e14 := e 14
  have e15 := e 15
  simp [Fin.sum_univ_succ, rectMarkTable, rectMarkTableList, chainMarkOf, tableShortP,
    zpow_n n hn, zpow_half n hn] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  clear_value a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 1000000 in
/-- **Types of the diagP option** (`n ≥ 2`): only `W2`, `W8`, `W13` occur. -/
theorem types_diagP :
    let a := rectMult (diagP.chains n)
    a 0 = 0 ∧ a 1 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 9 = 0 ∧ a 10 = 0 ∧ a 11 = 0 ∧ a 12 = 0 ∧ a 14 = 0 ∧ a 15 = 0 ∧
    2 * a 8 = 2 ^ (n / 2) * 2 ^ (n % 2) ∧ 2 * a 13 = 2 ^ (n / 2) * 0 ^ (n % 2) ∧
    4 * a 2 + 2 * a 8 + 2 * a 13 = 2 ^ n := by
  intro a
  have e : ∀ j : Fin 16, chainMarkOf (tableDiagP.getD j (false, 0, 0)) n = ∑ i, a i * rectMarkTable i j :=
    fun j => (marks_diagP j n).symm.trans (rect_marks_system _ j)
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
  have e10 := e 10; have e11 := e 11; have e12 := e 12; have e13 := e 13; have e14 := e 14
  have e15 := e 15
  simp [Fin.sum_univ_succ, rectMarkTable, rectMarkTableList, chainMarkOf, tableDiagP,
    zpow_n n hn, zpow_half n hn] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  clear_value a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 1000000 in
/-- **Types of the longB option** (`n ≥ 2`): no symmetry (`W0`) or a single flip. -/
theorem types_longB :
    let a := rectMult (longB.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 6 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧ a 10 = 0 ∧ a 11 = 0 ∧ a 12 = 0 ∧ a 13 = 0 ∧ a 14 = 0 ∧ a 15 = 0 ∧
    4 * a 1 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧ 4 * a 3 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧ 4 * a 5 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧
    4 * a 7 = 4 ^ (n / 2) * 4 ^ (n % 2) ∧
    8 * a 0 + 4 * (a 1 + a 3 + a 5 + a 7) = 4 ^ n := by
  intro a
  have e : ∀ j : Fin 16, chainMarkOf (tableLongB.getD j (false, 0, 0)) n = ∑ i, a i * rectMarkTable i j :=
    fun j => (marks_longB j n).symm.trans (rect_marks_system _ j)
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
  have e10 := e 10; have e11 := e 11; have e12 := e 12; have e13 := e 13; have e14 := e 14
  have e15 := e 15
  simp [Fin.sum_univ_succ, rectMarkTable, rectMarkTableList, chainMarkOf, tableLongB,
    zpow_n n hn, zpow_half n hn] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  clear_value a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 1000000 in
/-- **Types of the shortB option** (`n ≥ 2`): no symmetry (`W0`) or a single flip. -/
theorem types_shortB :
    let a := rectMult (shortB.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 6 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧ a 10 = 0 ∧ a 11 = 0 ∧ a 12 = 0 ∧ a 13 = 0 ∧ a 14 = 0 ∧ a 15 = 0 ∧
    4 * a 1 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧ 4 * a 3 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧ 4 * a 7 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧
    4 * a 5 = 4 ^ (n / 2) * 4 ^ (n % 2) ∧
    8 * a 0 + 4 * (a 1 + a 3 + a 5 + a 7) = 4 ^ n := by
  intro a
  have e : ∀ j : Fin 16, chainMarkOf (tableShortB.getD j (false, 0, 0)) n = ∑ i, a i * rectMarkTable i j :=
    fun j => (marks_shortB j n).symm.trans (rect_marks_system _ j)
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
  have e10 := e 10; have e11 := e 11; have e12 := e 12; have e13 := e 13; have e14 := e 14
  have e15 := e 15
  simp [Fin.sum_univ_succ, rectMarkTable, rectMarkTableList, chainMarkOf, tableShortB,
    zpow_n n hn, zpow_half n hn] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  clear_value a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 1000000 in
/-- **Types of the diagB option** (`n ≥ 2`): no symmetry (`W0`) or a single flip. -/
theorem types_diagB :
    let a := rectMult (diagB.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 6 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧ a 10 = 0 ∧ a 11 = 0 ∧ a 12 = 0 ∧ a 13 = 0 ∧ a 14 = 0 ∧ a 15 = 0 ∧
    4 * a 1 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧ 4 * a 5 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧ 4 * a 7 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧
    4 * a 3 = 4 ^ (n / 2) * 4 ^ (n % 2) ∧
    8 * a 0 + 4 * (a 1 + a 3 + a 5 + a 7) = 4 ^ n := by
  intro a
  have e : ∀ j : Fin 16, chainMarkOf (tableDiagB.getD j (false, 0, 0)) n = ∑ i, a i * rectMarkTable i j :=
    fun j => (marks_diagB j n).symm.trans (rect_marks_system _ j)
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
  have e10 := e 10; have e11 := e 11; have e12 := e 12; have e13 := e 13; have e14 := e 14
  have e15 := e 15
  simp [Fin.sum_univ_succ, rectMarkTable, rectMarkTableList, chainMarkOf, tableDiagB,
    zpow_n n hn, zpow_half n hn] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  clear_value a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Types

end ColumnarGSets.Instances.Rectangle
