module

public import Strata.Framework.Adjacency
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.Linarith

/-!
# Close-packed stacks

The classical close packing: three lateral positions `A`, `B`, `C` of a
layer, and two adjacent layers never in the same position (no `AA`). A row
is the position of one layer, a one-hot vector on three sites; the group
`S₃ × ℤ/2` permutes the positions (the in-plane symmetries of the
triangular lattice that exchange the three positions) and turns the stack
over. Two stacks are the same polytype when a symmetry carries one to the
other.

The count is closed (ADR-0019, phase 1), for every number of layers:
`4 N_{n+1} = 2ⁿ + 0ⁿ + 2^(n/2 + 1)`, that is
`1, 1, 2, 3, 6, 10, 20, 36, 72, 136, …` stacks of `1, 2, 3, …` layers
(`cp_count`, `cp_values`).

The profile (`cp_profile`): the identity fixes the three positions; a
transposition one (and its square all three); a three-cycle none (nor its
square).

## Main results

- `cp_profile`: the profiles of the twelve symmetries.
- **`cp_count`**: `4 N_{n+1} = 2ⁿ + 0ⁿ + 2^(n/2 + 1)`.
- `cp_values`: the first ten values.

## References

- [ADR-0019](../../../docs/adr/0019-adjacency-constraints-transfer-matrices.md).
-/

@[expose] public section

namespace Strata.Instances.ClosePacked

open Strata Strata.Framework
open Strata.Framework.ColumnarSpec

/-- **Close packing**: three sites (the positions `A`, `B`, `C`), a row is
the occupied one; `S₃` permutes them, turning over keeps a layer's
position. -/
abbrev cpSpec : FlipSpec where
  A := Bool
  r := 3
  P := Equiv.Perm (Fin 3)
  siteAct := MonoidHom.id _
  σ := 1
  hσ := mul_one 1

instance : Fintype cpSpec.P := inferInstanceAs (Fintype (Equiv.Perm (Fin 3)))
instance : DecidableEq cpSpec.P := inferInstanceAs (DecidableEq (Equiv.Perm (Fin 3)))
instance : Fintype cpSpec.A := inferInstanceAs (Fintype Bool)
instance : DecidableEq cpSpec.A := inferInstanceAs (DecidableEq Bool)

/-- Position `A`. -/
abbrev posA : cpSpec.toSpec.Row := ![true, false, false]

/-- The three positions: the orbit of `A`. -/
abbrev positions : RowSystem cpSpec.toSpec :=
  RowSystem.generated ((({posA} : Finset cpSpec.toSpec.Row)) : Set _)

/-- The close-packed stacks of `n` layers: adjacent layers differ. -/
abbrev cpChains (n : ℕ) := cpSpec.chainsNe positions n

/-- The number of close-packed polytypes of `n` layers. -/
noncomputable abbrev cpN (n : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel cpSpec.G (cpChains n)))

lemma card_P : Nat.card cpSpec.P = 6 := by
  change Nat.card (Equiv.Perm (Fin 3)) = 6
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- **The profiles**: the identity fixes three positions, a transposition
one, a three-cycle none; squares fix three, three, none. -/
theorem cp_profile :
    (Finset.univ : Finset cpSpec.G).val.map (profile cpSpec.eps positions) =
      {(true, 3, 3), (true, 1, 3), (true, 1, 3), (true, 1, 3), (true, 0, 0), (true, 0, 0),
       (false, 3, 3), (false, 1, 3), (false, 1, 3), (false, 1, 3), (false, 0, 0),
       (false, 0, 0)} := by
  rw [profile_eq_orbit _ positions posA (fun _ => mem_generated_singleton)]
  decide +kernel

/-- **Close-packed stacks, every length**:
`4 N_{n+1} = 2ⁿ + 0ⁿ + 2^(n/2 + 1)`. -/
theorem cp_count (n : ℕ) : 4 * cpN (n + 1) = 2 ^ n + 0 ^ n + 2 ^ (n / 2 + 1) := by
  have h := cpSpec.burnside_ne positions n
  rw [card_P, cp_profile] at h
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton, RowSystem.neTerm, ↓reduceIte,
    Bool.false_eq_true] at h
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    simp only [hn, ↓reduceIte, zero_ne_one, Nat.sub_self, zero_mul, one_mul,
      Nat.zero_sub, tsub_zero, zero_add, add_zero] at h <;>
    · norm_num at h
      rw [pow_succ]
      linarith

/-- The first ten values: `1, 1, 2, 3, 6, 10, 20, 36, 72, 136`. -/
theorem cp_values :
    [cpN 1, cpN 2, cpN 3, cpN 4, cpN 5, cpN 6, cpN 7, cpN 8, cpN 9, cpN 10] =
      [1, 1, 2, 3, 6, 10, 20, 36, 72, 136] := by
  have h := fun n => cp_count n
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5;
     have := h 6; have := h 7; have := h 8; have := h 9] <;> norm_num at this <;> omega

end Strata.Instances.ClosePacked
