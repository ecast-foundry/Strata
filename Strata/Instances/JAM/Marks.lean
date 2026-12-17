module

public import Strata.Instances.JAM.Enumeration

/-!
# Marks: fixed-point counts for the four binary JAM options

The Fixed-Point Table: the number `|Fix(g)|` of valid
`n`-layer chains fixed by each of the six conjugacy classes of
`G = S₃ × ℤ/2`, for the four binary options, **for every `n`**.

By `card_fixed_flip` (fixed chains by cycles of the layers), a class `g`
that keeps the layer order fixes `aⁿ` chains, and one that reverses it
fixes `b^(n/2) · a^(n%2)`, where `a`, `b` are the numbers of valid rows
fixed by `g` and `g²` (`fixOfProfile`). These numbers are counted on the
group (`fixRows_eq_orbitFix`) and checked by the kernel; the table is
`fixedProfile*`:

| class | `e` | `v` | `τ` | `τv` | `ω` | `ωv` |
|---|---|---|---|---|---|---|
| PL  | `3ⁿ`   | `3^⌈n/2⌉`  | `1` | `3^⌊n/2⌋` | `0` | `0` |
| BPL | `6ⁿ`   | `6^⌈n/2⌉`  | `0` | `6^(n/2)` (`n` even), `0` (odd) | `0` | `0` |
| BU  | `6ⁿ`   | `6^(n/2)` (even), `0` (odd) | `0` | `6^(n/2)` (even), `2·6^⌊n/2⌋` (odd) | `0` | `0` |
| BBU | `12ⁿ`  | `12^(n/2)` (even), `0` (odd) | `0` | `12^(n/2)` (even), `0` (odd) | `0` | `0` |

The values for `n = 2, 3` (the table) are `fixedProfile_values_*`.

## Main results

- `classRep`: the six class representatives `e, v, τ, τv, ω, ωv`.
- **`card_fixed_PL`**, …, **`card_fixed_BBU`**: `|Fix(g)|` for every class
  and every `n`.
- `fixedProfile_values_PL`, …: the values for `n = 2, 3`.

## History

Until 2026-12-01 this module checked the 48 values for `n = 2, 3` with
`native_decide` on a separate hand-written enumeration of the chains
(lists, a manual action `applyG'`, `K = Bool`; ADR-0006, ADR-0010). The
values are now corollaries of the general count on the formal model.

## References

- [ADR-0010](../../../docs/adr/0010-marks-tab-fixed.md).
- Related: `Instances/JAM/Enumeration.lean` (`jamSpec_isFlip`).
-/

@[expose] public section

namespace Strata.Instances.JAM

open Strata Strata.Framework
open Strata.Framework.ColumnarSpec

/-- The six conjugacy class representatives `e, v, τ, τv, ω, ωv` of
`S₃ × ℤ/2`, with `τ = (0 1)` and `ω = (0 1)(0 2)`. -/
def classRep {Atom : Type} {o : OptionType} (i : Fin 6) : Gs Atom o :=
  ([(1, 1), (1, Z2.v), (Equiv.swap 0 1, 1), (Equiv.swap 0 1, Z2.v),
    (Equiv.swap 0 1 * Equiv.swap 0 2, 1), (Equiv.swap 0 1 * Equiv.swap 0 2, Z2.v)] :
      List (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2))).getD i 1

/-- The fixed chains of `g`, as a function of its profile. -/
lemma card_fixed_eq_fixOfProfile {Atom : Type} [Fintype Atom] [DecidableEq Atom] {o : OptionType}
    (R : RowSystem (jamSpec Atom o)) [DecidablePred (· ∈ R)] (n : ℕ) (g : Gs Atom o) :
    Nat.card {c : (jamSpec Atom o).Chain n // c ∈ R.chains n ∧ g • c = c} =
      fixOfProfile n (decide (g.2 = 1), fixRows R g, fixRows R (g * g)) :=
  (card_fixed_flip (S := (jamSpec Atom o).toSpec) eps R jamSpec_isFlip n g).trans
    (fixCount_eq_fixOfProfile (S := (jamSpec Atom o).toSpec) eps R n g)

/-- The profiles `(keeps the layers?, a, b)` of the six classes. -/
def fixedProfilePL : Fin 6 → Bool × ℕ × ℕ :=
  ![(true, 3, 3), (false, 3, 3), (true, 1, 3), (false, 1, 3), (true, 0, 0), (false, 0, 0)]
/-- See `fixedProfilePL`. -/
def fixedProfileBPL : Fin 6 → Bool × ℕ × ℕ :=
  ![(true, 6, 6), (false, 6, 6), (true, 0, 6), (false, 0, 6), (true, 0, 0), (false, 0, 0)]
/-- See `fixedProfilePL`. -/
def fixedProfileBU : Fin 6 → Bool × ℕ × ℕ :=
  ![(true, 6, 6), (false, 0, 6), (true, 0, 6), (false, 2, 6), (true, 0, 0), (false, 0, 0)]
/-- See `fixedProfilePL`. -/
def fixedProfileBBU : Fin 6 → Bool × ℕ × ℕ :=
  ![(true, 12, 12), (false, 0, 12), (true, 0, 12), (false, 0, 12), (true, 0, 0), (false, 0, 0)]

/-- **Fixed-Point Table, PL, for every `n`.** -/
theorem card_fixed_PL (n : ℕ) (i : Fin 6) :
    Nat.card {c : (jamSpec Unit .planar).Chain n // c ∈ plRows.chains n ∧ (classRep i : Gs Unit .planar) • c = c} =
      fixOfProfile n (fixedProfilePL i) := by
  have h : ∀ i : Fin 6, (decide ((classRep i : Gs Unit .planar).2 = 1),
      orbitFix (S := (jamSpec Unit .planar).toSpec) (mkRow .zero (.pos ()) (.pos ())) (classRep i),
      orbitFix (S := (jamSpec Unit .planar).toSpec) (mkRow .zero (.pos ()) (.pos ()))
        (classRep i * classRep i)) = fixedProfilePL i := by
    decide +kernel
  rw [card_fixed_eq_fixOfProfile, fixRows_eq_orbitFix plRows (mkRow .zero (.pos ()) (.pos ()) : (jamSpec Unit .planar).Row) (fun _ => mem_generated_singleton),
    fixRows_eq_orbitFix plRows (mkRow .zero (.pos ()) (.pos ()) : (jamSpec Unit .planar).Row) (fun _ => mem_generated_singleton), h]

/-- **Fixed-Point Table, BPL, for every `n`.** -/
theorem card_fixed_BPL (n : ℕ) (i : Fin 6) :
    Nat.card {c : (jamSpec (Fin 2) .planar).Chain n // c ∈ bplRows.chains n ∧ (classRep i : Gs (Fin 2) .planar) • c = c} =
      fixOfProfile n (fixedProfileBPL i) := by
  have h : ∀ i : Fin 6, (decide ((classRep i : Gs (Fin 2) .planar).2 = 1),
      orbitFix (S := (jamSpec (Fin 2) .planar).toSpec) (mkRow .zero (.pos 0) (.pos 1)) (classRep i),
      orbitFix (S := (jamSpec (Fin 2) .planar).toSpec) (mkRow .zero (.pos 0) (.pos 1))
        (classRep i * classRep i)) = fixedProfileBPL i := by
    decide +kernel
  rw [card_fixed_eq_fixOfProfile, fixRows_eq_orbitFix bplRows (mkRow .zero (.pos 0) (.pos 1) : (jamSpec (Fin 2) .planar).Row) (fun _ => mem_generated_singleton),
    fixRows_eq_orbitFix bplRows (mkRow .zero (.pos 0) (.pos 1) : (jamSpec (Fin 2) .planar).Row) (fun _ => mem_generated_singleton), h]

/-- **Fixed-Point Table, BU, for every `n`.** -/
theorem card_fixed_BU (n : ℕ) (i : Fin 6) :
    Nat.card {c : (jamSpec (Fin 2) .buckled).Chain n // c ∈ buRows.chains n ∧ (classRep i : Gs (Fin 2) .buckled) • c = c} =
      fixOfProfile n (fixedProfileBU i) := by
  have h : ∀ i : Fin 6, (decide ((classRep i : Gs (Fin 2) .buckled).2 = 1),
      orbitFix (S := (jamSpec (Fin 2) .buckled).toSpec) (mkRow .zero (.pos 0) (.neg 0)) (classRep i),
      orbitFix (S := (jamSpec (Fin 2) .buckled).toSpec) (mkRow .zero (.pos 0) (.neg 0))
        (classRep i * classRep i)) = fixedProfileBU i := by
    decide +kernel
  rw [card_fixed_eq_fixOfProfile, fixRows_eq_orbitFix buRows (mkRow .zero (.pos 0) (.neg 0) : (jamSpec (Fin 2) .buckled).Row) (fun _ => mem_generated_singleton),
    fixRows_eq_orbitFix buRows (mkRow .zero (.pos 0) (.neg 0) : (jamSpec (Fin 2) .buckled).Row) (fun _ => mem_generated_singleton), h]

/-- **Fixed-Point Table, BBU, for every `n`.** -/
theorem card_fixed_BBU (n : ℕ) (i : Fin 6) :
    Nat.card {c : (jamSpec (Fin 2) .buckled).Chain n // c ∈ bbuRows.chains n ∧ (classRep i : Gs (Fin 2) .buckled) • c = c} =
      fixOfProfile n (fixedProfileBBU i) := by
  have h : ∀ i : Fin 6, (decide ((classRep i : Gs (Fin 2) .buckled).2 = 1),
      orbitFix (S := (jamSpec (Fin 2) .buckled).toSpec) (mkRow .zero (.pos 0) (.neg 1)) (classRep i),
      orbitFix (S := (jamSpec (Fin 2) .buckled).toSpec) (mkRow .zero (.pos 0) (.neg 1))
        (classRep i * classRep i)) = fixedProfileBBU i := by
    decide +kernel
  rw [card_fixed_eq_fixOfProfile, fixRows_eq_orbitFix bbuRows (mkRow .zero (.pos 0) (.neg 1) : (jamSpec (Fin 2) .buckled).Row) (fun _ => mem_generated_singleton),
    fixRows_eq_orbitFix bbuRows (mkRow .zero (.pos 0) (.neg 1) : (jamSpec (Fin 2) .buckled).Row) (fun _ => mem_generated_singleton), h]

/-! ## The table for `n = 2, 3`

Rows `e, v, τ, τv, ω, ωv`. -/

theorem fixedProfile_values_PL :
    (List.finRange 6).map (fun i => fixOfProfile 2 (fixedProfilePL i)) = [9, 3, 1, 3, 0, 0] ∧
      (List.finRange 6).map (fun i => fixOfProfile 3 (fixedProfilePL i)) = [27, 9, 1, 3, 0, 0] := by
  decide +kernel

theorem fixedProfile_values_BPL :
    (List.finRange 6).map (fun i => fixOfProfile 2 (fixedProfileBPL i)) = [36, 6, 0, 6, 0, 0] ∧
      (List.finRange 6).map (fun i => fixOfProfile 3 (fixedProfileBPL i)) = [216, 36, 0, 0, 0, 0] := by
  decide +kernel

theorem fixedProfile_values_BU :
    (List.finRange 6).map (fun i => fixOfProfile 2 (fixedProfileBU i)) = [36, 6, 0, 6, 0, 0] ∧
      (List.finRange 6).map (fun i => fixOfProfile 3 (fixedProfileBU i)) = [216, 0, 0, 12, 0, 0] := by
  decide +kernel

theorem fixedProfile_values_BBU :
    (List.finRange 6).map (fun i => fixOfProfile 2 (fixedProfileBBU i)) = [144, 12, 0, 12, 0, 0] ∧
      (List.finRange 6).map (fun i => fixOfProfile 3 (fixedProfileBBU i)) = [1728, 0, 0, 0, 0, 0] := by
  decide +kernel

end Strata.Instances.JAM
