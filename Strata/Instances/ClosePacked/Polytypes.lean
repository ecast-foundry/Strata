module

public import Strata.Framework.AdjacencyPeriodic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.Divisors
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.LinearCombination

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

**Polar layers** (a Zn–S double layer, whose tetrahedra all point one way,
cannot be turned over): the group is `ℤ/k × S₃`, and the counts are the ZnS
polytypes, `0, 1, 1, 2, 1, 4, 3, 8, 11, 20, 31, 64, 105, 202`
(`polarPoly_values`), divisor sums of McLarnan's primitive ZnS table
(OEIS A011957; `polarPoly_eq_sum_primitive`). Both cases are one proof
over any group of the period `Γ →* D_k` (`genPoly_of_sum`).

The Burnside sum is `burnside_periodic_ne`: each symmetry contributes a
closed form in the numbers of positions it (and its powers) fixes, so the
kernel evaluates `12 k` small integers.

## Main results

- `cpPoly_of_sum`: the orbit count from the kernel-evaluated sum.
- **`cpPoly_values`**: `k = 1, …, 14`.
- **`cpPoly_eq_sum_primitive`**: the divisor sums of McLarnan's table.
- **`polarPoly_values`**, **`polarPoly_eq_sum_primitive`**: ZnS polytypes.
- **`cpPoly_closed`**, **`polarPoly_closed`**: every period `k`,
  `12k · N(k) = Σ_{d ∣ k} φ(d) T(d, k/d) + R(k)` and
  `6k · N_polar(k) = Σ_{d ∣ k} φ(d) T(d, k/d)`, with
  `T(d, D) = 2^D + 2(−1)^D + [2 ∣ d] 3·2^D + [3 ∣ d] 2(2^D − (−1)^D)`
  (the rotations of order `d`) and `R(k) = 3k·2^(k/2)` (`k` even),
  `2k (2^L − (−1)^L)` (`k = 2L + 1`) (the reflections).
- `cpPoly_polarPoly`: `6k (2N − N_polar) = R(k)`, the polytypes equal to
  their reverse.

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

/-- The positions fixed by a permutation. -/
def fixCount (π : Equiv.Perm (Fin 3)) : ℕ := (Finset.univ.filter fun y : Fin 3 => π y = y).card

/-- The fixed-point count of a symmetry, computably. -/
def cpTerm (k : ℕ) : DihedralGroup k → Equiv.Perm (Fin 3) → ℤ
  | r s, π => ((fixCount (π ^ (k / Nat.gcd s.val k)) : ℤ) - 1) ^ Nat.gcd s.val k +
      (-1) ^ Nat.gcd s.val k * ((fixCount π : ℤ) - 1)
  | sr s, π => reflNe k s.val (fixCount π) (fixCount (π * π))

/-! ## Any group of the period -/

section General

variable {k : ℕ} {Γ : Type} [Group Γ] (ρ₀ : Γ →* DihedralGroup k)

/-- `S₃` permutes the positions; the group of the period does not touch
them. -/
instance : MulAction (Γ × Equiv.Perm (Fin 3)) CPos :=
  MulAction.compHom (Fin 3) (MonoidHom.snd Γ (Equiv.Perm (Fin 3)))

/-- The group of the period acts on the positions through `ρ₀`. -/
abbrev genρ : Γ × Equiv.Perm (Fin 3) →* DihedralGroup k := ρ₀.comp (MonoidHom.fst _ _)

lemma ne_adj : IsAdjInvariantP (genρ ρ₀) (fun x y : CPos => x ≠ y) := by
  intro g x y h
  split
  · exact fun e => h (MulAction.injective g e)
  · exact fun e => h (MulAction.injective g e).symm

/-- The close-packed periodic stacks of period `k`. -/
abbrev genPeriodic := chainsP (genρ ρ₀) (fun x y : CPos => x ≠ y) (ne_adj ρ₀)

/-- The number of close-packed polytypes of period `k` under `Γ × S₃`. -/
noncomputable abbrev genPoly : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (Γ × Equiv.Perm (Fin 3)) (genPeriodic ρ₀)))

omit [Group Γ] in
lemma card_fix [Group Γ] (g : Γ × Equiv.Perm (Fin 3)) :
    Nat.card {y : CPos // g • y = y} = fixCount g.2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

lemma term_eq (g : Γ × Equiv.Perm (Fin 3)) :
    periodicNeTerm (Y := CPos) (genρ ρ₀) g = cpTerm k (ρ₀ g.1) g.2 := by
  unfold periodicNeTerm
  simp only [MonoidHom.comp_apply, MonoidHom.coe_fst]
  generalize ρ₀ g.1 = d
  cases d <;> simp only [cpTerm, card_fix, Prod.pow_snd, Prod.snd_mul]

/-- Burnside with the computable terms. -/
theorem genPoly_sum [Fintype Γ] [NeZero k] :
    (genPoly ρ₀ * Nat.card (Γ × Equiv.Perm (Fin 3)) : ℤ) =
      ∑ g : Γ × Equiv.Perm (Fin 3), cpTerm k (ρ₀ g.1) g.2 := by
  have h := burnside_periodic_ne (Y := CPos) (ρ := genρ ρ₀) _ (ne_adj ρ₀) (fun _ _ => Iff.rfl)
  simpa only [term_eq] using h

/-- The orbit count from the kernel-evaluated Burnside sum. -/
theorem genPoly_of_sum [Fintype Γ] [NeZero k] (v m : ℕ)
    (hm : Nat.card (Γ × Equiv.Perm (Fin 3)) = m) (hm0 : 0 < m)
    (hs : (∑ g : Γ × Equiv.Perm (Fin 3), cpTerm k (ρ₀ g.1) g.2) = v * m) : genPoly ρ₀ = v := by
  have h := genPoly_sum ρ₀
  rw [hm, hs] at h
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  exact_mod_cast mul_right_cancel₀ hm' h

end General

/-! ## Turning over allowed: Barlow packings -/

/-- The symmetries of a period of `k` close-packed layers. -/
abbrev PolyG (k : ℕ) : Type := DihedralGroup k × Equiv.Perm (Fin 3)

/-- The number of close-packed polytypes of period `k`. -/
noncomputable abbrev cpPoly (k : ℕ) : ℕ := genPoly (MonoidHom.id (DihedralGroup k))

lemma card_polyG (k : ℕ) : Nat.card (PolyG k) = 12 * k := by
  rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin, show Nat.factorial 3 = 6 from rfl]
  ring

/-- The orbit count from the kernel-evaluated Burnside sum. -/
theorem cpPoly_of_sum (k : ℕ) [NeZero k] (v : ℕ)
    (hs : (∑ g : PolyG k, cpTerm k g.1 g.2) = v * (12 * k)) : cpPoly k = v :=
  genPoly_of_sum _ v (12 * k) (card_polyG k) (by have := NeZero.pos k; omega) (by exact_mod_cast hs)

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

/-! ## Polar layers: ZnS polytypes -/

/-- The symmetries of a period of `k` polar close-packed layers (a Zn–S
double layer cannot be turned over): rotations of the period, `S₃`. -/
abbrev PolarG (k : ℕ) : Type := Multiplicative (ZMod k) × Equiv.Perm (Fin 3)

/-- The number of polar close-packed polytypes (ZnS polytypes) of period `k`. -/
noncomputable abbrev polarPoly (k : ℕ) : ℕ := genPoly (dihRot k)

lemma card_polarG (k : ℕ) [NeZero k] : Nat.card (PolarG k) = 6 * k := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin, show Nat.factorial 3 = 6 from rfl, Fintype.card_multiplicative, ZMod.card]
  ring

/-- The orbit count from the kernel-evaluated Burnside sum. -/
theorem polarPoly_of_sum (k : ℕ) [NeZero k] (v : ℕ)
    (hs : (∑ g : PolarG k, cpTerm k (dihRot k g.1) g.2) = v * (6 * k)) : polarPoly k = v :=
  genPoly_of_sum _ v (6 * k) (card_polarG k) (by have := NeZero.pos k; omega) (by exact_mod_cast hs)

/-- **Polar close-packed polytypes (ZnS), every period up to 14**:
`0, 1, 1, 2, 1, 4, 3, 8, 11, 20, 31, 64, 105, 202`. They differ from the
Barlow count from `k = 9` on: the first polytypes that are not their own
reverse appear. -/
theorem polarPoly_values :
    [polarPoly 1, polarPoly 2, polarPoly 3, polarPoly 4, polarPoly 5, polarPoly 6, polarPoly 7,
      polarPoly 8, polarPoly 9, polarPoly 10, polarPoly 11, polarPoly 12, polarPoly 13,
      polarPoly 14] =
      [0, 1, 1, 2, 1, 4, 3, 8, 11, 20, 31, 64, 105, 202] := by
  rw [polarPoly_of_sum 1 0 (by decide +kernel), polarPoly_of_sum 2 1 (by decide +kernel),
    polarPoly_of_sum 3 1 (by decide +kernel), polarPoly_of_sum 4 2 (by decide +kernel),
    polarPoly_of_sum 5 1 (by decide +kernel), polarPoly_of_sum 6 4 (by decide +kernel),
    polarPoly_of_sum 7 3 (by decide +kernel), polarPoly_of_sum 8 8 (by decide +kernel),
    polarPoly_of_sum 9 11 (by decide +kernel), polarPoly_of_sum 10 20 (by decide +kernel),
    polarPoly_of_sum 11 31 (by decide +kernel), polarPoly_of_sum 12 64 (by decide +kernel),
    polarPoly_of_sum 13 105 (by decide +kernel), polarPoly_of_sum 14 202 (by decide +kernel)]

/-- ZnS polytypes of **primitive** period `m` (McLarnan's table; OEIS
A011957), for `m = 1, …, 14`. -/
def primitiveZnS : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 6
  | 9 => 10
  | 10 => 18
  | 11 => 31
  | 12 => 59
  | 13 => 105
  | 14 => 198
  | _ => 0

/-- **The polar counts are the divisor sums of McLarnan's primitive ZnS
counts**, for `k = 1, …, 14`. -/
theorem polarPoly_eq_sum_primitive :
    [polarPoly 1, polarPoly 2, polarPoly 3, polarPoly 4, polarPoly 5, polarPoly 6, polarPoly 7,
      polarPoly 8, polarPoly 9, polarPoly 10, polarPoly 11, polarPoly 12, polarPoly 13,
      polarPoly 14] =
      (List.range 14).map fun i => ∑ d ∈ (i + 1).divisors, primitiveZnS d := by
  rw [polarPoly_values]
  decide +kernel

/-! ## Closed forms for every period -/

section Closed

/-- The rows fixed by a power of a permutation of three positions, from
the rows the permutation fixes: the identity (3), a transposition (1:
its even powers fix all), a three-cycle (0: powers divisible by 3 fix
all). -/
def powFix (f q : ℕ) : ℕ :=
  if f = 3 then 3 else if f = 1 then (if 2 ∣ q then 3 else 1) else (if 3 ∣ q then 3 else 0)

lemma fixCount_pow (π : Equiv.Perm (Fin 3)) (q : ℕ) :
    fixCount (π ^ q) = powFix (fixCount π) q := by
  have h6 : ∀ π : Equiv.Perm (Fin 3), π ^ 6 = 1 := by decide
  have hr : ∀ π : Equiv.Perm (Fin 3), ∀ r < 6, fixCount (π ^ r) = powFix (fixCount π) r := by
    decide
  have hq : π ^ q = π ^ (q % 6) := by
    conv_lhs => rw [← Nat.mod_add_div q 6]
    rw [pow_add, pow_mul, h6, one_pow, mul_one]
  rw [hq, hr π _ (Nat.mod_lt _ (by norm_num))]
  unfold powFix
  simp only [Nat.dvd_mod_iff (by norm_num : 2 ∣ 6), Nat.dvd_mod_iff (by norm_num : 3 ∣ 6)]

/-- A sum over `S₃` of a function of the fixed positions: one identity,
three transpositions, two three-cycles. -/
lemma sum_perm3 (F : ℕ → ℤ) :
    ∑ π : Equiv.Perm (Fin 3), F (fixCount π) = F 3 + 3 * F 1 + 2 * F 0 := by
  rw [Finset.sum_comp, show (Finset.univ : Finset (Equiv.Perm (Fin 3))).image fixCount =
    {3, 1, 0} from by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton,
    show (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => fixCount π = 3).card = 1 from by decide,
    show (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => fixCount π = 1).card = 3 from by decide,
    show (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => fixCount π = 0).card = 2 from by decide]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul]
  ring

/-- The contribution of the rotations of order `d` (blocks of `D = k / d`
layers), all of `S₃` together. -/
def polyRot (d D : ℕ) : ℤ :=
  2 ^ D + 2 * (-1) ^ D + (if 2 ∣ d then 3 * 2 ^ D else 0) +
    (if 3 ∣ d then 2 * (2 ^ D - (-1) ^ D) else 0)

/-- The contribution of all the reflections, all of `S₃` together. -/
def polyRefl (k : ℕ) : ℤ :=
  if k % 2 = 0 then 3 * k * 2 ^ (k / 2) else 2 * k * (2 ^ (k / 2) - (-1) ^ (k / 2))

lemma sum_rot_perm (k : ℕ) (s : ZMod k) (hD : 0 < Nat.gcd s.val k) :
    ∑ π : Equiv.Perm (Fin 3), cpTerm k (r s) π =
      polyRot (k / Nat.gcd s.val k) (Nat.gcd s.val k) := by
  simp only [cpTerm, fixCount_pow]
  rw [sum_perm3 (fun f => ((powFix f (k / Nat.gcd s.val k) : ℕ) - 1 : ℤ) ^ Nat.gcd s.val k +
    (-1) ^ Nat.gcd s.val k * ((f : ℤ) - 1))]
  unfold polyRot powFix
  generalize k / Nat.gcd s.val k = q
  obtain ⟨D, hD'⟩ : ∃ D, Nat.gcd s.val k = D + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hD).symm⟩
  rw [hD']
  by_cases h2 : 2 ∣ q <;> by_cases h3 : 3 ∣ q <;>
    simp only [h2, h3, ↓reduceIte, show ¬ ((1 : ℕ) = 3) by decide, show ¬ ((0 : ℕ) = 3) by decide,
      show ¬ ((0 : ℕ) = 1) by decide, show ((3 : ℕ) : ℤ) = 3 from rfl,
      show ((1 : ℕ) : ℤ) = 1 from rfl, show ((0 : ℕ) : ℤ) = 0 from rfl] <;> ring

lemma sum_refl_perm (k : ℕ) (s : ZMod k) :
    ∑ π : Equiv.Perm (Fin 3), cpTerm k (sr s) π =
      reflNe k s.val 3 3 + 3 * reflNe k s.val 1 3 + 2 * reflNe k s.val 0 0 := by
  simp only [cpTerm, ← pow_two, fixCount_pow]
  rw [sum_perm3 (fun f => reflNe k s.val f (powFix f 2))]
  simp [powFix]

lemma reflNe_zero (k s : ℕ) : reflNe k s 0 0 = 0 := by
  unfold reflNe
  split_ifs <;> ring

/-- A sum over `ℤ/k` as a sum over `0, …, k − 1`. -/
lemma sum_zmod_val (k : ℕ) [NeZero k] (F : ℕ → ℤ) :
    ∑ s : ZMod k, F s.val = ∑ i ∈ Finset.range k, F i := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos k)).symm⟩
  exact Fin.sum_univ_eq_sum_range (fun i => F i) (n + 1)

lemma sum_range_parity (L : ℕ) (a b : ℤ) :
    ∑ i ∈ Finset.range (2 * L), (if i % 2 = 0 then a else b) = L * (a + b) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [show 2 * L % 2 = 0 by omega, show (2 * L + 1) % 2 = 1 by omega,
      show ¬ ((1 : ℕ) = 0) by decide, ↓reduceIte]
    push_cast
    ring

lemma sum_refl (k : ℕ) [NeZero k] :
    ∑ s : ZMod k, (reflNe k s.val 3 3 + 3 * reflNe k s.val 1 3 + 2 * reflNe k s.val 0 0) =
      polyRefl k := by
  rw [sum_zmod_val k (fun i => reflNe k i 3 3 + 3 * reflNe k i 1 3 + 2 * reflNe k i 0 0)]
  simp only [reflNe_zero, mul_zero, add_zero]
  unfold polyRefl reflNe
  have hg := fun L => mul_gW (3 : ℤ) L
  rcases Nat.even_or_odd' k with ⟨L, rfl | rfl⟩
  · simp only [show 2 * L % 2 = 0 by omega, show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte,
      show 2 * L / 2 = L by omega]
    refine (Finset.sum_congr rfl (g := fun i => if i % 2 = 0 then 12 * gW 3 L + 6 * (-1) ^ L else
      12 * gW 3 (L - 1) + 6 * (-1) ^ (L - 1)) fun i _ => by split_ifs <;> ring).trans ?_
    rw [sum_range_parity]
    rcases L with _ | L
    · simp
    · simp only [Nat.add_sub_cancel]
      have h1 := hg (L + 1)
      have h0 := hg L
      push_cast
      linear_combination (4 * (L + 1 : ℤ)) * h1 + (4 * (L + 1 : ℤ)) * h0
  · simp only [show (2 * L + 1) % 2 = 1 by omega, ↓reduceIte, show (2 * L + 1) / 2 = L by omega]
    rw [Finset.sum_const, Finset.card_range]
    have h1 := hg L
    simp only [nsmul_eq_mul]
    push_cast
    linear_combination (2 * (2 * L + 1 : ℤ)) * h1

/-- A sum over `ℤ/k` of a function of the order, grouped by the order. -/
lemma sum_addOrderOf_int (k : ℕ) [NeZero k] (F : ℕ → ℤ) :
    ∑ a : ZMod k, F (addOrderOf a) = ∑ d ∈ k.divisors, (Nat.totient d : ℤ) * F d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := addOrderOf) (t := k.divisors)
    (fun a _ => Nat.mem_divisors.2 ⟨by simpa [ZMod.card] using addOrderOf_dvd_card (x := a),
      NeZero.ne k⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  have := IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod k) (d := d)
    (by simpa [ZMod.card] using Nat.dvd_of_mem_divisors hd)
  exact_mod_cast (by simpa using this)

lemma sum_rot (k : ℕ) [NeZero k] :
    ∑ s : ZMod k, polyRot (k / Nat.gcd s.val k) (Nat.gcd s.val k) =
      ∑ d ∈ k.divisors, (Nat.totient d : ℤ) * polyRot d (k / d) := by
  rw [← sum_addOrderOf_int k (fun d => polyRot d (k / d))]
  refine Finset.sum_congr rfl fun s _ => ?_
  have ho : addOrderOf s = k / Nat.gcd s.val k := by
    conv_lhs => rw [← ZMod.natCast_zmod_val s]
    rw [ZMod.addOrderOf_coe _ (NeZero.ne k), Nat.gcd_comm]
  rw [ho, Nat.div_div_self (Nat.gcd_dvd_right _ _) (NeZero.ne k)]

lemma sum_rot_all (k : ℕ) [NeZero k] :
    ∑ s : ZMod k, ∑ π : Equiv.Perm (Fin 3), cpTerm k (r s) π =
      ∑ d ∈ k.divisors, (Nat.totient d : ℤ) * polyRot d (k / d) := by
  rw [← sum_rot k]
  exact Finset.sum_congr rfl fun s _ =>
    sum_rot_perm k s (Nat.gcd_pos_of_pos_right _ (NeZero.pos k))

/-- **Close-packed polytypes (Barlow packings), every period `k`**:
`12k · N(k) = Σ_{d ∣ k} φ(d) T(d, k/d) + R(k)`, with `T` the rotations of
order `d` (`polyRot`) and `R` the reflections (`polyRefl`):
`3k · 2^(k/2)` for even `k`, `2k (2^⌊k/2⌋ − (−1)^⌊k/2⌋)` for odd `k`. -/
theorem cpPoly_closed (k : ℕ) [NeZero k] :
    (12 * k * cpPoly k : ℤ) =
      (∑ d ∈ k.divisors, (Nat.totient d : ℤ) * polyRot d (k / d)) + polyRefl k := by
  have h := genPoly_sum (MonoidHom.id (DihedralGroup k))
  rw [card_polyG, Fintype.sum_prod_type] at h
  rw [← sum_rot_all, ← sum_refl, show (12 * k * cpPoly k : ℤ) = cpPoly k * ((12 * k : ℕ) : ℤ) by
    push_cast; ring, h, ← Equiv.sum_comp DihedralGroup.equivSum.symm, Fintype.sum_sum_type]
  simp only [MonoidHom.id_apply, DihedralGroup.equivSum, Equiv.coe_fn_symm_mk]
  congr 1
  exact Finset.sum_congr rfl fun s _ => sum_refl_perm k s

/-- **Polar close-packed polytypes (ZnS), every period `k`**:
`6k · N(k) = Σ_{d ∣ k} φ(d) T(d, k/d)`. -/
theorem polarPoly_closed (k : ℕ) [NeZero k] :
    (6 * k * polarPoly k : ℤ) = ∑ d ∈ k.divisors, (Nat.totient d : ℤ) * polyRot d (k / d) := by
  have h := genPoly_sum (dihRot k)
  rw [card_polarG, Fintype.sum_prod_type] at h
  rw [← sum_rot_all, show (6 * k * polarPoly k : ℤ) = polarPoly k * ((6 * k : ℕ) : ℤ) by
    push_cast; ring, h]
  exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ => rfl

/-- **Polytypes equal to their reverse**: a polytype that can be turned
over onto itself is one polar polytype, a pair of reverses is two, so
`2 N − N_polar` counts the first kind, and it is `R(k) / 6k`:
`2^(k/2 − 1)` for even `k`, `(2^⌊k/2⌋ − (−1)^⌊k/2⌋) / 3` for odd `k`. -/
theorem cpPoly_polarPoly (k : ℕ) [NeZero k] :
    (6 * k * (2 * cpPoly k - polarPoly k) : ℤ) = polyRefl k := by
  linear_combination cpPoly_closed k - polarPoly_closed k

end Closed

end Strata.Instances.ClosePacked
