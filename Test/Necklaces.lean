module

public import Strata.Framework.FixedPoints
public import Strata.Framework.Involution
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Test: periodic stacks (binary necklaces and bracelets)

The polytype literature counts **periodic** stackings: a sequence of `k`
layers repeated forever, so that a cyclic shift of the sequence (and, for
non-polar layers, turning it over) gives the same structure. With two
stacking choices per layer this is the count of binary necklaces. This file
checks the framework against those counts. It needs no change to the
framework: for each `k` the layer group is the dihedral group `D_k` (or the
cyclic group `ℤ/k`) acting on the `k` positions of the period.

The setting is that of Salzmann, Kahlenberg, Krüger and Netzer (Acta Cryst.
A82, 2026): one site, two colours (`Bool`, the two stacking vectors `t₁`,
`t₂`), equivalence under cyclic shift (periodicity), colour swap
(exchangeability) and, for non-polar layers, turning over (reversibility).
Their Table 1 lists the **primitive** necklaces (OEIS A000046 with turning
over, A000048 without); the counts here include the non-primitive ones
(OEIS A000011 and A000013), which are the sums of the primitive counts over
the divisors of `k`.

## Main definitions

- `dihAct k`: `D_k` acting on `ℤ/k` (rotations and reflections).
- `periodicSpec n H ρ`: one site, alphabet `Bool`, layer group `H × ℤ/2`,
  with `H` acting on the `n + 1` positions through `ρ : H →* D_{n+1}` and
  `ℤ/2` swapping the colours.
- `braceletSpec n` (`H = D_{n+1}`, turning over allowed) and
  `necklaceSpec n` (`H = ℤ/(n+1)`, rotations only).

## Main results

- `burnside_periodic`: Burnside's lemma of the framework, as a sum of
  fixed-chain counts the kernel can evaluate.
- **`bracelets_k`**, **`necklaces_k`** (`k = 1, …, 8`): the number of
  orbits is `1, 2, 2, 4, 4, 8, 9, 18` (A000011) and `1, 2, 2, 4, 4, 8, 10, 20`
  (A000013).
- **`bracelets_eq_sum_primitive`**, **`necklaces_eq_sum_primitive`**: for
  `k ≤ 8` these are the divisor sums of the primitive counts in Salzmann et
  al.'s Table 1.
-/

@[expose] public section

namespace Strata.Test.Necklaces

open Strata Strata.Framework DihedralGroup

/-! ## The dihedral group on the positions of a period -/

/-- `D_k` acting on `ℤ/k`: `r i` rotates by `i`, `sr i` reflects. -/
def dihPerm (k : ℕ) : DihedralGroup k → Equiv.Perm (ZMod k)
  | r i => Equiv.addRight i
  | sr i => ⟨fun x => -x - i, fun x => -x - i, fun x => by ring, fun x => by ring⟩

/-- **`D_k` acting on the `k` positions of a period.** -/
def dihAct (k : ℕ) : DihedralGroup k →* Equiv.Perm (ZMod k) where
  toFun := dihPerm k
  map_one' := by
    rw [one_def]
    ext x
    simp [dihPerm]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;> ext x <;>
      simp [dihPerm, Equiv.Perm.mul_apply, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;> ring

/-- `D_{n+1}` acting on `Fin k'`: the dihedral action when `k' = n + 1`,
trivial otherwise (only `k' = n + 1` is used). -/
def layerDih (n k' : ℕ) : DihedralGroup (n + 1) →* Equiv.Perm (Fin k') :=
  if h : n + 1 = k' then
    (Equiv.permCongrHom (finCongr h)).toMonoidHom.comp (dihAct (n + 1))
  else 1

/-- The rotations `ℤ/k → D_k`. -/
def rotHom (k : ℕ) : Multiplicative (ZMod k) →* DihedralGroup k where
  toFun a := r (Multiplicative.toAdd a)
  map_one' := one_def.symm
  map_mul' _ _ := (r_mul_r _ _).symm

/-! ## Periodic specs -/

section Periodic

variable (n : ℕ) (H : Type) [Group H] (ρ : H →* DihedralGroup (n + 1))

/-- **Periodic binary stacks of period `n + 1`**: one site, alphabet `Bool`,
layer group `H × ℤ/2`. `H` acts on the positions through `ρ`; the `ℤ/2`
factor swaps the two colours. -/
def periodicSpec : ColumnarSpec where
  A := Bool
  r := 1
  P := Equiv.Perm (Fin 1)
  K := H × Multiplicative (ZMod 2)
  colAct := MonoidHom.id _
  atomAct := (involutionHom (Equiv.swap false true) (Equiv.swap_mul_self false true)).comp
    (MonoidHom.snd _ _)
  layerAct k' := ((layerDih n k').comp ρ).comp (MonoidHom.fst _ _)

instance : Fintype (periodicSpec n H ρ).A := inferInstanceAs (Fintype Bool)
instance : DecidableEq (periodicSpec n H ρ).A := inferInstanceAs (DecidableEq Bool)
instance : Fintype (periodicSpec n H ρ).P := inferInstanceAs (Fintype (Equiv.Perm (Fin 1)))
instance : DecidableEq (periodicSpec n H ρ).P :=
  inferInstanceAs (DecidableEq (Equiv.Perm (Fin 1)))
instance [Fintype H] : Fintype (periodicSpec n H ρ).K :=
  inferInstanceAs (Fintype (H × Multiplicative (ZMod 2)))
instance [DecidableEq H] : DecidableEq (periodicSpec n H ρ).K :=
  inferInstanceAs (DecidableEq (H × Multiplicative (ZMod 2)))
instance (k : ℕ) : DecidableEq ((periodicSpec n H ρ).Chain k) := fun c d =>
  decidable_of_iff (∀ i j, c.rows i j = d.rows i j)
    ⟨ColumnarSpec.Chain.ext, fun h _ _ => h ▸ rfl⟩

/-- Every row is valid: both stacking choices are allowed at every layer. -/
abbrev allRows : RowSystem (periodicSpec n H ρ) := ⊤

/-- **Burnside for periodic stacks**, as a sum the kernel can evaluate:
`|X/G| · |G| = Σ_g #{chains fixed by g}`. -/
theorem burnside_periodic [Fintype H] [DecidableEq H] (k : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel ((periodicSpec n H ρ).P × (periodicSpec n H ρ).K)
        ((allRows n H ρ).chains k))) *
        Nat.card ((periodicSpec n H ρ).P × (periodicSpec n H ρ).K) =
      ∑ g : (periodicSpec n H ρ).P × (periodicSpec n H ρ).K,
        (Finset.univ.filter fun c : (periodicSpec n H ρ).Chain k => g • c = c).card := by
  rw [RowSystem.burnside_fixed (allRows n H ρ)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun c =>
      (⟨fun h => h.2, fun h => ⟨fun _ => trivial, h⟩⟩ :
        c ∈ (allRows n H ρ).chains k ∧ g • c = c ↔ g • c = c)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The orbit count from the kernel-evaluated Burnside sum. -/
theorem card_orbits_of_sum [Fintype H] [DecidableEq H] (k v m : ℕ)
    (hG : Nat.card ((periodicSpec n H ρ).P × (periodicSpec n H ρ).K) = m) (hm : 0 < m)
    (hs : (∑ g : (periodicSpec n H ρ).P × (periodicSpec n H ρ).K,
        (Finset.univ.filter fun c : (periodicSpec n H ρ).Chain k => g • c = c).card) = v * m) :
    Nat.card (Quotient (MulAction.orbitRel ((periodicSpec n H ρ).P × (periodicSpec n H ρ).K)
        ((allRows n H ρ).chains k))) = v := by
  have h := burnside_periodic n H ρ k
  rw [hG, hs] at h
  exact Nat.eq_of_mul_eq_mul_right hm h

end Periodic

/-- **Bracelets**: turning over allowed (non-polar layers). -/
abbrev braceletSpec (n : ℕ) : ColumnarSpec :=
  periodicSpec n (DihedralGroup (n + 1)) (MonoidHom.id _)

/-- **Necklaces**: rotations only (polar layers). -/
abbrev necklaceSpec (n : ℕ) : ColumnarSpec :=
  periodicSpec n (Multiplicative (ZMod (n + 1))) (rotHom (n + 1))

/-- The number of binary bracelets of length `n + 1`, colours interchangeable. -/
noncomputable abbrev bracelets (n : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel ((braceletSpec n).P × (braceletSpec n).K)
    ((allRows n (DihedralGroup (n + 1)) (MonoidHom.id _)).chains (n + 1))))

/-- The number of binary necklaces of length `n + 1`, colours interchangeable. -/
noncomputable abbrev necklaces (n : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel ((necklaceSpec n).P × (necklaceSpec n).K)
    ((allRows n (Multiplicative (ZMod (n + 1))) (rotHom (n + 1))).chains (n + 1))))

/-! ## Bracelets (A000011) -/

/-- `1` bracelets of length `1`. -/
theorem bracelets_1 : bracelets 0 = 1 :=
  card_orbits_of_sum 0 _ _ (1) 1 4 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `2` bracelets of length `2`. -/
theorem bracelets_2 : bracelets 1 = 2 :=
  card_orbits_of_sum 1 _ _ (2) 2 8 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `2` bracelets of length `3`. -/
theorem bracelets_3 : bracelets 2 = 2 :=
  card_orbits_of_sum 2 _ _ (3) 2 12 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `4` bracelets of length `4`. -/
theorem bracelets_4 : bracelets 3 = 4 :=
  card_orbits_of_sum 3 _ _ (4) 4 16 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `4` bracelets of length `5`. -/
theorem bracelets_5 : bracelets 4 = 4 :=
  card_orbits_of_sum 4 _ _ (5) 4 20 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `8` bracelets of length `6`. -/
theorem bracelets_6 : bracelets 5 = 8 :=
  card_orbits_of_sum 5 _ _ (6) 8 24 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `9` bracelets of length `7`. -/
theorem bracelets_7 : bracelets 6 = 9 :=
  card_orbits_of_sum 6 _ _ (7) 9 28 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `18` bracelets of length `8`. -/
theorem bracelets_8 : bracelets 7 = 18 :=
  card_orbits_of_sum 7 _ _ (8) 18 32 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-! ## Necklaces (A000013) -/

/-- `1` necklaces of length `1`. -/
theorem necklaces_1 : necklaces 0 = 1 :=
  card_orbits_of_sum 0 _ _ (1) 1 2 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `2` necklaces of length `2`. -/
theorem necklaces_2 : necklaces 1 = 2 :=
  card_orbits_of_sum 1 _ _ (2) 2 4 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `2` necklaces of length `3`. -/
theorem necklaces_3 : necklaces 2 = 2 :=
  card_orbits_of_sum 2 _ _ (3) 2 6 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `4` necklaces of length `4`. -/
theorem necklaces_4 : necklaces 3 = 4 :=
  card_orbits_of_sum 3 _ _ (4) 4 8 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `4` necklaces of length `5`. -/
theorem necklaces_5 : necklaces 4 = 4 :=
  card_orbits_of_sum 4 _ _ (5) 4 10 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `8` necklaces of length `6`. -/
theorem necklaces_6 : necklaces 5 = 8 :=
  card_orbits_of_sum 5 _ _ (6) 8 12 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `10` necklaces of length `7`. -/
theorem necklaces_7 : necklaces 6 = 10 :=
  card_orbits_of_sum 6 _ _ (7) 10 14 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-- `20` necklaces of length `8`. -/
theorem necklaces_8 : necklaces 7 = 20 :=
  card_orbits_of_sum 7 _ _ (8) 20 16 (by rw [Nat.card_eq_fintype_card]; decide +kernel)
    (by norm_num) (by decide +kernel)

/-! ## Against Salzmann et al., Table 1

Their Table 1 counts **primitive** periodic stacks (no shorter repeating
period): A000046 with turning over, A000048 without. Every periodic stack
of length `k` has a primitive period `d ∣ k`, so the counts above are the
divisor sums of theirs. -/

/-- Primitive bracelets of length `m` (Salzmann et al., Table 1, first line;
OEIS A000046), for `m = 1, …, 8`. -/
def primitiveBracelets : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 5
  | 7 => 8
  | 8 => 14
  | _ => 0

/-- Primitive necklaces of length `m` (Salzmann et al., Table 1, second line;
OEIS A000048), for `m = 1, …, 8`. -/
def primitiveNecklaces : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 5
  | 7 => 9
  | 8 => 16
  | _ => 0

/-- **The bracelet counts are the divisor sums of Salzmann's primitive counts**
(turning over allowed), for `k = 1, …, 8`. -/
theorem bracelets_eq_sum_primitive :
    [bracelets 0, bracelets 1, bracelets 2, bracelets 3, bracelets 4, bracelets 5, bracelets 6,
      bracelets 7] =
      (List.range 8).map fun i => ∑ d ∈ (i + 1).divisors, primitiveBracelets d := by
  rw [bracelets_1, bracelets_2, bracelets_3, bracelets_4, bracelets_5, bracelets_6, bracelets_7,
    bracelets_8]
  decide +kernel

/-- **The necklace counts are the divisor sums of Salzmann's primitive counts**
(rotations only), for `k = 1, …, 8`. -/
theorem necklaces_eq_sum_primitive :
    [necklaces 0, necklaces 1, necklaces 2, necklaces 3, necklaces 4, necklaces 5, necklaces 6,
      necklaces 7] =
      (List.range 8).map fun i => ∑ d ∈ (i + 1).divisors, primitiveNecklaces d := by
  rw [necklaces_1, necklaces_2, necklaces_3, necklaces_4, necklaces_5, necklaces_6, necklaces_7,
    necklaces_8]
  decide +kernel

/-- info: 'Strata.Test.Necklaces.bracelets_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bracelets_8

/-- info: 'Strata.Test.Necklaces.necklaces_eq_sum_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms necklaces_eq_sum_primitive

end Strata.Test.Necklaces
