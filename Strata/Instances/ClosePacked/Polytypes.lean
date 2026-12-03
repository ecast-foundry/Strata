module

public import Strata.Framework.AdjacencyPeriodic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.Divisors

/-!
# Close-packed polytypes

The periodic version of `Instances/ClosePacked/Stacks.lean`: a period of
`k` layers, each in one of the three lateral positions `A`, `B`, `C`,
repeated forever, two adjacent layers never in the same position, the last
layer of the period included (it lies under the first of the next period).
The group is `D_k × S₃`: `D_k` moves the period (rotations shift the
origin, reflections turn the stack over), `S₃` permutes the positions.

The orbits are the close-packed polytypes with period `k` (`cpPoly k`):
`0, 1, 1, 2, 1, 4, 3, 8, 8, 18, 21, 48, 63, 133` for `k = 1, …, 14`
(`cpPoly_values`). Those with **primitive** period `k` (no shorter period)
are the published table of close-packed polytypes (McLarnan 1981; OEIS
A011768): `1, 1, 1, 1, 2, 3, 6, 7, 16, 21, 43, 63, 129` for
`k = 2, …, 14`, and the counts above are their divisor sums
(`cpPoly_eq_sum_primitive`).

The Burnside sum is `burnside_periodic_ne`: each symmetry contributes a
closed form in the numbers of positions it (and its powers) fixes, so the
kernel evaluates `12 k` small integers.

## Main results

- `cpPoly_of_sum`: the orbit count from the kernel-evaluated sum.
- **`cpPoly_values`**: `k = 1, …, 14`.
- **`cpPoly_eq_sum_primitive`**: the divisor sums of McLarnan's table.

## References

- T. McLarnan, Z. Kristallogr. 155 (1981) 269–291.
- [ADR-0019](../../../docs/adr/0019-adjacency-constraints-transfer-matrices.md), phase 2.
-/

@[expose] public section

namespace Strata.Instances.ClosePacked

open Strata.Framework DihedralGroup

/-- The three positions `A`, `B`, `C`. -/
def CPos : Type := Fin 3

instance : Fintype CPos := inferInstanceAs (Fintype (Fin 3))
instance : DecidableEq CPos := inferInstanceAs (DecidableEq (Fin 3))

/-- The symmetries of a period of `k` close-packed layers. -/
abbrev PolyG (k : ℕ) : Type := DihedralGroup k × Equiv.Perm (Fin 3)

/-- `S₃` permutes the positions; `D_k` does not touch them. -/
instance (k : ℕ) : MulAction (PolyG k) CPos :=
  MulAction.compHom (Fin 3) (MonoidHom.snd (DihedralGroup k) (Equiv.Perm (Fin 3)))

lemma polyG_smul (k : ℕ) (g : PolyG k) (y : CPos) : g • y = (g.2 y : Fin 3) := rfl

/-- `D_k` acts on the period. -/
abbrev polyρ (k : ℕ) : PolyG k →* DihedralGroup k := MonoidHom.fst _ _

lemma ne_adj (k : ℕ) : IsAdjInvariantP (polyρ k) (fun x y : CPos => x ≠ y) := by
  intro g x y h
  split
  · exact fun e => h (MulAction.injective g e)
  · exact fun e => h (MulAction.injective g e).symm

/-- The close-packed periodic stacks of period `k`. -/
abbrev cpPeriodic (k : ℕ) := chainsP (polyρ k) (fun x y : CPos => x ≠ y) (ne_adj k)

/-- The number of close-packed polytypes of period `k`. -/
noncomputable abbrev cpPoly (k : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (PolyG k) (cpPeriodic k)))

/-- The positions fixed by a permutation. -/
def fixCount (π : Equiv.Perm (Fin 3)) : ℕ := (Finset.univ.filter fun y : Fin 3 => π y = y).card

/-- The fixed-point count of a symmetry, computably. -/
def cpTerm (k : ℕ) : DihedralGroup k → Equiv.Perm (Fin 3) → ℤ
  | r s, π => ((fixCount (π ^ (k / Nat.gcd s.val k)) : ℤ) - 1) ^ Nat.gcd s.val k +
      (-1) ^ Nat.gcd s.val k * ((fixCount π : ℤ) - 1)
  | sr s, π => reflNe k s.val (fixCount π) (fixCount (π * π))

lemma card_fix (k : ℕ) (g : PolyG k) : Nat.card {y : CPos // g • y = y} = fixCount g.2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

lemma term_eq (k : ℕ) (g : PolyG k) : periodicNeTerm (Y := CPos) (polyρ k) g = cpTerm k g.1 g.2 := by
  obtain ⟨d, π⟩ := g
  cases d <;> simp only [periodicNeTerm, cpTerm, MonoidHom.coe_fst, card_fix, Prod.pow_snd,
    Prod.snd_mul]

lemma card_polyG (k : ℕ) : Nat.card (PolyG k) = 12 * k := by
  rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin, show Nat.factorial 3 = 6 from rfl]
  ring

/-- The orbit count from the kernel-evaluated Burnside sum. -/
theorem cpPoly_of_sum (k : ℕ) [NeZero k] (v : ℕ)
    (hs : (∑ g : PolyG k, cpTerm k g.1 g.2) = v * (12 * k)) : cpPoly k = v := by
  have h := burnside_periodic_ne (Y := CPos) (ρ := polyρ k) _ (ne_adj k) (fun _ _ => Iff.rfl)
  simp only [term_eq, card_polyG] at h
  rw [hs] at h
  have hk : (0 : ℤ) < 12 * k := by have := NeZero.pos k; omega
  exact_mod_cast mul_right_cancel₀ hk.ne' h

/-- **Close-packed polytypes, every period up to 14**:
`0, 1, 1, 2, 1, 4, 3, 8, 8, 18, 21, 48, 63, 133`. -/
theorem cpPoly_values :
    [cpPoly 1, cpPoly 2, cpPoly 3, cpPoly 4, cpPoly 5, cpPoly 6, cpPoly 7, cpPoly 8, cpPoly 9,
      cpPoly 10, cpPoly 11, cpPoly 12, cpPoly 13, cpPoly 14] =
      [0, 1, 1, 2, 1, 4, 3, 8, 8, 18, 21, 48, 63, 133] := by
  rw [cpPoly_of_sum 1 0 (by decide +kernel), cpPoly_of_sum 2 1 (by decide +kernel),
    cpPoly_of_sum 3 1 (by decide +kernel), cpPoly_of_sum 4 2 (by decide +kernel),
    cpPoly_of_sum 5 1 (by decide +kernel), cpPoly_of_sum 6 4 (by decide +kernel),
    cpPoly_of_sum 7 3 (by decide +kernel), cpPoly_of_sum 8 8 (by decide +kernel),
    cpPoly_of_sum 9 8 (by decide +kernel), cpPoly_of_sum 10 18 (by decide +kernel),
    cpPoly_of_sum 11 21 (by decide +kernel), cpPoly_of_sum 12 48 (by decide +kernel),
    cpPoly_of_sum 13 63 (by decide +kernel), cpPoly_of_sum 14 133 (by decide +kernel)]

/-- Close-packed polytypes of **primitive** period `m` (McLarnan's table;
OEIS A011768), for `m = 1, …, 14`. -/
def primitiveCP : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 6
  | 9 => 7
  | 10 => 16
  | 11 => 21
  | 12 => 43
  | 13 => 63
  | 14 => 129
  | _ => 0

/-- **The polytype counts are the divisor sums of McLarnan's primitive
counts**, for `k = 1, …, 14`: every polytype of period `k` has a primitive
period `d ∣ k`. -/
theorem cpPoly_eq_sum_primitive :
    [cpPoly 1, cpPoly 2, cpPoly 3, cpPoly 4, cpPoly 5, cpPoly 6, cpPoly 7, cpPoly 8, cpPoly 9,
      cpPoly 10, cpPoly 11, cpPoly 12, cpPoly 13, cpPoly 14] =
      (List.range 14).map fun i => ∑ d ∈ (i + 1).divisors, primitiveCP d := by
  rw [cpPoly_values]
  decide +kernel

end Strata.Instances.ClosePacked
