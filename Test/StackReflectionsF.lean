module

public import Test.StackReflections
public import Test.StackIsomorphisms
public import Mathlib.Tactic.LinearCombination

/-!
# Test: the classes of reflections for non-polar stacks

For an even period `k = 2m + 2` and the non-polar option, an achiral stack is
fixed by reflections through layers (`i` even), between layers (`i` odd), or
both. The reflections fixing a stack `x` are a coset of the rotations fixing
it, so (`refl_parity_even`, `refl_parity_odd`):

* if the minimal period is even, they all have the same parity: the stack is
  of class *through* or *between*;
* if it is odd, half of them are through and half between (*mixed*).

Counting stabilizers (`Alphabets/Chirality.lean`) gives, with `T`, `B`, `M`
the numbers of orbits of each class:

* `2^(k/2 + 1) = 2T + M` and `2^(k/2) = 2B + M`.

With `k = 2^a q` (`q` odd) the mixed stacks are the achiral stacks of odd
period, and they are `A(q) = 2^((q+1)/2)` (`mix_count`), so

* `T = 2^(k/2) − 2^((q−1)/2)`, `B = 2^(k/2 − 1) − 2^((q−1)/2)`, `M = 2^((q+1)/2)`.

## Main results

- `stabRefl`: reflections of a given parity fixing a stack.
- **`refl_parity_even`**, **`refl_parity_odd`**: the parity structure.
- `stabRefl_smul`: the parity counts are invariant.
- **`class_identity`**: `4 Σ_{par i = t} |Fix(s_i)| = 2|G| C_t + |G| M`.
- **`through_count`**, **`between_count`**, **`mix_count`**,
  **`classes_closed`**: the three classes for every even period.
-/

@[expose] public section

namespace Strata.Test.Necklaces

open Strata Strata.Framework Strata.Alphabets Function DihedralGroup MulAction

section F

variable (m : ℕ)

/-- The non-polar spec of period `2m + 2`. -/
abbrev fSpec : ProductSpec :=
  stackSpec (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) 1

/-- Its group. -/
abbrev GF : Type := (fSpec m).P × (fSpec m).K

/-- Its stacks. -/
abbrev XF : Type :=
  (stackRows (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) 1).chains
    (2 * m + 1 + 1)

/-- A reflection with index of parity `t`. -/
def reflPar (t : ZMod 2) (g : GF m) : Prop := ∃ i, g.2 = sr i ∧ par m i = t

/-- Reflections of parity `t` fixing `x`. -/
noncomputable abbrev stabRefl (t : ZMod 2) (x : XF m) : ℕ := stabPart x (reflPar m t)

lemma par_natCast (a : ℕ) : par m (a : ZMod (2 * m + 1 + 1)) = (a : ZMod 2) := map_natCast _ _

/-- `j` rotation steps, as one group element. -/
lemma srotElt_powF (j : ℕ) :
    (srotElt (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) 1 (r 1)) ^ j =
      (((1 : (fSpec m).P), r (j : ZMod (2 * m + 1 + 1))) : GF m) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, ih]
    show ((1 : (fSpec m).P) * 1, r (j : ZMod (2 * m + 1 + 1)) * r 1) = _
    rw [mul_one]
    congr 1
    erw [r_mul_r, Nat.cast_succ]

/-- The rotation by `a` fixes a stack iff its minimal period divides `a`. -/
lemma rot_fix_iff (a : ZMod (2 * m + 1 + 1)) (x : XF m) :
    (((1 : (fSpec m).P), r a) : GF m) • x = x ↔
      speriod (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) 1 (r 1) x.1 ∣
        ZMod.val a := by
  rw [speriod, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, smul_iterate,
    srotElt_powF, ZMod.natCast_zmod_val, Subtype.ext_iff]
  rfl

lemma par_val (a : ZMod (2 * m + 1 + 1)) : par m a = ((ZMod.val a : ℕ) : ZMod 2) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact par_natCast m _

lemma par_eq_zero_iff (a : ZMod (2 * m + 1 + 1)) : par m a = 0 ↔ Even (ZMod.val a) := by
  rw [par_val, ZMod.natCast_eq_zero_iff_even]

/-- The element `(1, h)` of the group. -/
abbrev gel (h : DihedralGroup (2 * m + 1 + 1)) : GF m := ((1 : (fSpec m).P), h)

lemma eq_gel (g : GF m) : g = gel m g.2 := by
  rcases g with ⟨p, h⟩
  rw [Subsingleton.elim p 1]

/-- Two reflections fixing a stack differ by a rotation fixing it. -/
lemma rot_of_refl_refl {i j : ZMod (2 * m + 1 + 1)} {x : XF m}
    (hi : gel m (sr i) • x = x) (hj : gel m (sr j) • x = x) : gel m (r (j - i)) • x = x := by
  have : gel m (r (j - i)) = gel m (sr i) * gel m (sr j) := by
    show _ = ((1 : (fSpec m).P) * 1, sr i * sr j)
    rw [mul_one, sr_mul_sr]
    rfl
  rw [this, mul_smul, hj, hi]

/-- The period of a stack. -/
noncomputable abbrev perF (x : XF m) : ℕ :=
  speriod (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) 1 (r 1) x.1

lemma perF_dvd (x : XF m) : perF m x ∣ 2 * m + 1 + 1 :=
  speriod_dvd (2 * m + 1) _ (MonoidHom.id _) 1 (r 1) rfl rfl x.1

/-- The rotation by the period fixes the stack. -/
lemma rot_perF_fix (x : XF m) : gel m (r (perF m x : ZMod (2 * m + 1 + 1))) • x = x := by
  rw [rot_fix_iff, ZMod.val_natCast]
  exact (Nat.dvd_mod_iff (perF_dvd m x)).2 dvd_rfl

/-- **Even period: all the reflections fixing a stack have the same parity.** -/
theorem refl_parity_even (x : XF m) (he : Even (perF m x)) :
    stabRefl m 0 x = 0 ∨ stabRefl m 1 x = 0 := by
  by_contra h
  simp only [not_or] at h
  obtain ⟨⟨g0, hg0, i, hi, hpi⟩⟩ := (Nat.card_ne_zero.1 h.1).1
  obtain ⟨⟨g1, hg1, j, hj, hpj⟩⟩ := (Nat.card_ne_zero.1 h.2).1
  rw [eq_gel m g0, hi] at hg0
  rw [eq_gel m g1, hj] at hg1
  have hrot := rot_of_refl_refl m hg0 hg1
  rw [rot_fix_iff] at hrot
  have h2 : par m (j - i) = 0 := (par_eq_zero_iff m _).2 ((even_iff_two_dvd.1 he).trans hrot |>
    even_iff_two_dvd.2)
  rw [map_sub, hpi, hpj] at h2
  exact absurd h2 (by decide)

/-- **Odd period: as many reflections of each parity fix a stack**: composing
with the rotation by the (odd) period flips the parity. -/
theorem refl_parity_odd (x : XF m) (ho : Odd (perF m x)) : stabRefl m 0 x = stabRefl m 1 x := by
  set P : ZMod (2 * m + 1 + 1) := (perF m x : ZMod (2 * m + 1 + 1))
  have hP : par m P = 1 := by
    rw [par_natCast]
    obtain ⟨t, ht⟩ := ho
    rw [ht]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have hfix := rot_perF_fix m x
  unfold stabRefl stabPart
  refine Nat.card_congr
    { toFun := fun g => ⟨g.1 * gel m (r P), by rw [mul_smul, hfix, g.2.1], by
        obtain ⟨i, hi, hpi⟩ := g.2.2
        refine ⟨i + P, ?_, ?_⟩
        · rw [eq_gel m g.1, hi]
          show sr i * r P = _
          rw [sr_mul_r]
        · rw [map_add, hpi, hP]
          rfl⟩
      invFun := fun g => ⟨g.1 * (gel m (r P))⁻¹, by
          rw [mul_smul, inv_smul_eq_iff.2 hfix.symm, g.2.1], by
        obtain ⟨i, hi, hpi⟩ := g.2.2
        refine ⟨i - P, ?_, ?_⟩
        · rw [eq_gel m g.1, hi]
          show sr i * (r P)⁻¹ = _
          rw [inv_r, sr_mul_r, sub_eq_add_neg]
        · rw [map_sub, hpi, hP]
          rfl⟩
      left_inv := fun g => Subtype.ext (mul_inv_cancel_right _ _)
      right_inv := fun g => Subtype.ext (inv_mul_cancel_right _ _) }

lemma reflPar_sr (t : ZMod 2) (p : (fSpec m).P) (e : ZMod (2 * m + 1 + 1)) :
    reflPar m t ((p, sr e) : GF m) ↔ par m e = t := by
  constructor
  · rintro ⟨i, hi, hp⟩
    have : e = i := by
      have hh : (sr e : DihedralGroup (2 * m + 1 + 1)) = sr i := hi
      exact sr.inj hh
    rw [this, hp]
  · intro h
    exact ⟨e, rfl, h⟩

lemma not_reflPar_r (t : ZMod 2) (p : (fSpec m).P) (a : ZMod (2 * m + 1 + 1)) :
    ¬ reflPar m t ((p, r a) : GF m) := by
  rintro ⟨i, hi, _⟩
  have hh : (r a : DihedralGroup (2 * m + 1 + 1)) = sr i := hi
  cases hh

/-- **Reflections split by parity.** -/
lemma not_mem_rotSub_iff (g : GF m) :
    g ∉ rotSub (2 * m + 1) 1 ↔ reflPar m 0 g ∨ reflPar m 1 g := by
  rcases g with ⟨p, a | i⟩
  · exact iff_of_false (fun h => h (mem_rotSub_r _ _ p a))
      (by rintro (h | h) <;> exact not_reflPar_r m _ p a h)
  · refine iff_of_true (not_mem_rotSub_sr _ _ p i) ?_
    rw [reflPar_sr, reflPar_sr]
    exact z2_cases _

lemma not_reflPar_both (g : GF m) : ¬ (reflPar m 0 g ∧ reflPar m 1 g) := by
  rcases g with ⟨p, a | i⟩
  · exact fun h => not_reflPar_r m 0 p a h.1
  · rw [reflPar_sr, reflPar_sr]
    rintro ⟨h0, h1⟩
    rw [h0] at h1
    exact absurd h1 (by decide)

lemma stab_out_eq (x : XF m) :
    stabPart x (· ∉ rotSub (2 * m + 1) 1) = stabRefl m 0 x + stabRefl m 1 x := by
  classical
  unfold stabRefl stabPart
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun g => if h : reflPar m 0 g.1 then .inl ⟨g.1, g.2.1, h⟩
        else .inr ⟨g.1, g.2.1, ((not_mem_rotSub_iff m g.1).1 g.2.2).resolve_left h⟩
      invFun := fun s => match s with
        | .inl g => ⟨g.1, g.2.1, (not_mem_rotSub_iff m g.1).2 (.inl g.2.2)⟩
        | .inr g => ⟨g.1, g.2.1, (not_mem_rotSub_iff m g.1).2 (.inr g.2.2)⟩
      left_inv := fun g => by
        by_cases h : reflPar m 0 g.1 <;> simp [h]
      right_inv := fun s => by
        rcases s with g | g
        · simp [g.2.2]
        · have : ¬ reflPar m 0 g.1 := fun h => not_reflPar_both m g.1 ⟨h, g.2.2⟩
          simp [this] }

/-- **Conjugation preserves the parity of a reflection.** -/
lemma reflPar_conj (t : ZMod 2) (g h : GF m) : reflPar m t (g⁻¹ * h * g) ↔ reflPar m t h := by
  rcases g with ⟨p, d⟩
  rcases h with ⟨q, hh⟩
  have key1 : ∀ u w : ZMod 2, u + w + w = u := by decide
  have key2 : ∀ u w : ZMod 2, w - (u - w) = u := by decide
  rcases d with j | l <;> rcases hh with a | i
  · show reflPar m t (_, (r j)⁻¹ * r a * r j) ↔ _
    rw [inv_r, r_mul_r, r_mul_r]
    exact iff_of_false (not_reflPar_r m t _ _) (not_reflPar_r m t _ _)
  · show reflPar m t (_, (r j)⁻¹ * sr i * r j) ↔ _
    rw [inv_r, r_mul_sr, sr_mul_r, reflPar_sr, reflPar_sr, map_add, map_sub, map_neg,
      sub_neg_eq_add, key1]
  · show reflPar m t (_, (sr l)⁻¹ * r a * sr l) ↔ _
    rw [inv_sr, sr_mul_r, sr_mul_sr]
    exact iff_of_false (not_reflPar_r m t _ _) (not_reflPar_r m t _ _)
  · show reflPar m t (_, (sr l)⁻¹ * sr i * sr l) ↔ _
    rw [inv_sr, sr_mul_sr, r_mul_sr, reflPar_sr, reflPar_sr, map_sub, map_sub, key2]

/-- **The parity counts are invariant under the group.** -/
lemma stabRefl_smul (t : ZMod 2) (g : GF m) (x : XF m) :
    stabRefl m t (g • x) = stabRefl m t x := by
  unfold stabRefl stabPart
  exact Nat.card_congr
    { toFun := fun h => ⟨g⁻¹ * h.1 * g, by
          rw [mul_smul, mul_smul, h.2.1, inv_smul_smul], (reflPar_conj m t g h.1).2 h.2.2⟩
      invFun := fun h => ⟨g * h.1 * g⁻¹, by
          rw [mul_smul, mul_smul, inv_smul_smul, h.2.1], by
        have := (reflPar_conj m t g (g * h.1 * g⁻¹)).1
        rw [show g⁻¹ * (g * h.1 * g⁻¹) * g = h.1 by simp [mul_assoc]] at this
        exact this h.2.2⟩
      left_inv := fun h => Subtype.ext (by simp [mul_assoc])
      right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }


/-! ## The three classes and their counts -/

lemma hNF : (rotSub (2 * m + 1) (1 : DihedralGroup (2 * m + 1 + 1) →* Multiplicative (ZMod 2))).Normal :=
  Subgroup.normal_of_index_eq_two (rotSub_index _ _)

/-- Achiral stacks fixed only by reflections of parity `t` (`t = 0`: through
layers; `t = 1`: between layers). -/
def clsSub (t : ZMod 2) : SubMulAction (GF m) (XF m) where
  carrier := {x | Achiral (rotSub (2 * m + 1) 1) x ∧ stabRefl m (t + 1) x = 0}
  smul_mem' g x hx := ⟨(achiral_smul_iff (hNF m) g x).2 hx.1, (stabRefl_smul m _ g x).trans hx.2⟩

/-- Stacks fixed by reflections of both parities. -/
def mixSub : SubMulAction (GF m) (XF m) where
  carrier := {x | stabRefl m 0 x ≠ 0 ∧ stabRefl m 1 x ≠ 0}
  smul_mem' g x hx := ⟨(stabRefl_smul m _ g x).trans_ne hx.1, (stabRefl_smul m _ g x).trans_ne hx.2⟩

/-- The pointwise count behind the class identity. -/
lemma four_stabRefl (t : ZMod 2) (x : XF m) [Decidable (x ∈ clsSub m t)] [Decidable (x ∈ mixSub m)] :
    4 * stabRefl m t x =
      2 * (if x ∈ clsSub m t then Nat.card {g : GF m // g • x = x} else 0) +
        (if x ∈ mixSub m then Nat.card {g : GF m // g • x = x} else 0) := by
  have hsplit := stab_eq_add (rotSub (2 * m + 1) 1) x
  have hout := stab_out_eq m x
  by_cases ha : Achiral (rotSub (2 * m + 1) 1) x
  · have hin := stabPart_in_eq_out (rotSub (2 * m + 1) 1) (rotSub_index _ _) ha
    have hS : Nat.card {g : GF m // g • x = x} = 2 * (stabRefl m 0 x + stabRefl m 1 x) := by
      rw [hsplit, hin, hout]
      ring
    have hmix : stabRefl m 0 x ≠ 0 → stabRefl m 1 x ≠ 0 → stabRefl m 0 x = stabRefl m 1 x :=
      fun h0 h1 => by
        rcases Nat.even_or_odd (perF m x) with he | ho
        · exact ((refl_parity_even m x he).elim h0 h1).elim
        · exact refl_parity_odd m x ho
    rcases z2_cases t with rfl | rfl
    · by_cases h1 : stabRefl m 1 x = 0
      · have hc : x ∈ clsSub m 0 := ⟨ha, by simpa using h1⟩
        have hm : x ∉ mixSub m := fun h => h.2 h1
        simp only [hc, hm, ↓reduceIte]
        omega
      · have hc : x ∉ clsSub m 0 := fun h => h1 (by simpa using h.2)
        simp only [hc, ↓reduceIte]
        by_cases h0 : stabRefl m 0 x = 0
        · have hm : x ∉ mixSub m := fun h => h.1 h0
          simp only [hm, ↓reduceIte, h0]
        · have hm : x ∈ mixSub m := ⟨h0, h1⟩
          simp only [hm, ↓reduceIte]
          have := hmix h0 h1
          omega
    · by_cases h0 : stabRefl m 0 x = 0
      · have hc : x ∈ clsSub m 1 := ⟨ha, by rw [show (1 : ZMod 2) + 1 = 0 by decide]; exact h0⟩
        have hm : x ∉ mixSub m := fun h => h.1 h0
        simp only [hc, hm, ↓reduceIte]
        omega
      · have hc : x ∉ clsSub m 1 := fun h => h0 (by
          have := h.2
          rwa [show (1 : ZMod 2) + 1 = 0 by decide] at this)
        simp only [hc, ↓reduceIte]
        by_cases h1 : stabRefl m 1 x = 0
        · have hm : x ∉ mixSub m := fun h => h.2 h1
          simp only [hm, ↓reduceIte, h1]
        · have hm : x ∈ mixSub m := ⟨h0, h1⟩
          simp only [hm, ↓reduceIte]
          have := hmix h0 h1
          omega
  · have h0 := stabPart_out_eq_zero (rotSub (2 * m + 1) 1) ha
    rw [hout] at h0
    have hc : x ∉ clsSub m t := fun h => ha h.1
    have hm : x ∉ mixSub m := fun h => h.1 (by omega)
    simp only [hc, hm, ↓reduceIte]
    have : stabRefl m t x = 0 := by
      rcases z2_cases t with rfl | rfl <;> omega
    omega

open Classical in
/-- **The class identity**: `4 Σ_{i of parity t} |Fix(s_i)| = 2|G| C_t + |G| M`. -/
theorem class_identity (t : ZMod 2) :
    4 * ∑ g ∈ Finset.univ.filter (reflPar m t), Nat.card {y : XF m // g • y = y} =
      2 * (Nat.card (Quotient (orbitRel (GF m) (clsSub m t))) * Nat.card (GF m)) +
        Nat.card (Quotient (orbitRel (GF m) (mixSub m))) * Nat.card (GF m) := by
  classical
  let _ : Fintype (XF m) := Fintype.ofFinite _
  rw [sum_fix_filter, orbits_mul_card_eq_sum_stab, orbits_mul_card_eq_sum_stab]
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ clsSub m t)) (fun x => by simp)
      (fun x => Nat.card {g : GF m // g • x = x}),
    ← Finset.sum_subtype (Finset.univ.filter (· ∈ mixSub m)) (fun x => by simp)
      (fun x => Nat.card {g : GF m // g • x = x}),
    Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => four_stabRefl m t x


/-! ## The counts -/

lemma card_GF : Nat.card (GF m) = 4 * (m + 1) := by
  rw [Nat.card_prod, show Nat.card (fSpec m).P = 1 from Nat.card_unique, one_mul]
  show Nat.card (DihedralGroup (2 * m + 1 + 1)) = _
  rw [DihedralGroup.nat_card]
  ring

open Classical in
/-- The reflections of parity `t`, summed: `Σ_{par i = t} |Fix(s_i)|`. -/
lemma sum_reflPar (t : ZMod 2) :
    ∑ g ∈ Finset.univ.filter (reflPar m t), Nat.card {y : XF m // g • y = y} =
      ∑ i : ZMod (2 * m + 1 + 1),
        if Even (ZMod.val i) then (if t = 0 then 4 * 2 ^ m else 0)
        else (if t = 1 then 2 ^ (m + 1) else 0) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_subsingleton _ (1 : (fSpec m).P)]
  erw [sum_dihedral]
  simp only [not_reflPar_r, ↓reduceIte, Finset.sum_const_zero, zero_add, reflPar_sr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ProductSpec.natCard_fixed_subtype, card_fix_refl_stack (2 * m + 1) _ (MonoidHom.id _) 1
    (1, sr i) i rfl]
  have hk : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
  have h1 : (2 * m + 1 + 1 - 2) / 2 = m := by omega
  have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h3 : (2 * m + 1 + 1) % 2 = 0 := by omega
  have hc : colourFix ((1 : DihedralGroup (2 * m + 1 + 1) →* Multiplicative (ZMod 2)) (sr i)) = 2 :=
    rfl
  rw [hc]
  rcases z2_cases t with rfl | rfl
  · by_cases he : Even (ZMod.val i)
    · have hp : par m i = 0 := (par_eq_zero_iff m i).2 he
      simp only [hp, he, hk, and_self, ↓reduceIte, h1]
      ring
    · have hp : ¬ par m i = 0 := fun h => he ((par_eq_zero_iff m i).1 h)
      simp only [hp, he, ↓reduceIte, show ¬ ((0 : ZMod 2) = 1) from by decide]
  · by_cases he : Even (ZMod.val i)
    · have hp : ¬ par m i = 1 := by
        rw [(par_eq_zero_iff m i).2 he]
        decide
      simp only [hp, he, ↓reduceIte, show ¬ ((1 : ZMod 2) = 0) from by decide]
    · have hp : par m i = 1 := by
        rcases z2_cases (par m i) with h | h
        · exact absurd ((par_eq_zero_iff m i).1 h) he
        · exact h
      simp only [hp, he, hk, and_false, ↓reduceIte, h2, h3, pow_zero, mul_one]

/-- **Through layers**: `2T + M = 2^(k/2 + 1)`. -/
theorem through_count :
    2 * Nat.card (Quotient (orbitRel (GF m) (clsSub m 0))) +
        Nat.card (Quotient (orbitRel (GF m) (mixSub m))) = 2 ^ (m + 2) := by
  have h := class_identity m 0
  rw [sum_reflPar, sum_parity, card_GF] at h
  simp only [↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 * (m + 1) by omega)
  zify at h ⊢
  linear_combination (-1 : ℤ) * h

/-- **Between layers**: `2B + M = 2^(k/2)`. -/
theorem between_count :
    2 * Nat.card (Quotient (orbitRel (GF m) (clsSub m 1))) +
        Nat.card (Quotient (orbitRel (GF m) (mixSub m))) = 2 ^ (m + 1) := by
  have h := class_identity m 1
  rw [sum_reflPar, sum_parity, card_GF] at h
  simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 * (m + 1) by omega)
  zify at h ⊢
  linear_combination (-1 : ℤ) * h


/-! ## The mixed class: achiral stacks of odd period -/

lemma one_le_stab_in (x : XF m) : 1 ≤ stabPart x (· ∈ rotSub (2 * m + 1) 1) := by
  unfold stabPart
  exact Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2
    ⟨⟨⟨1, one_smul _ _, (rotSub (2 * m + 1) 1).one_mem⟩⟩, inferInstance⟩)

/-- **The mixed stacks are the achiral stacks of odd period.** -/
lemma mem_mixSub_iff (x : XF m) :
    x ∈ mixSub m ↔ Achiral (rotSub (2 * m + 1) 1) x ∧ Odd (perF m x) := by
  have hout := stab_out_eq m x
  constructor
  · rintro ⟨h0, h1⟩
    have ha : Achiral (rotSub (2 * m + 1) 1) x := by
      by_contra ha
      have := stabPart_out_eq_zero (rotSub (2 * m + 1) 1) ha
      omega
    refine ⟨ha, Nat.not_even_iff_odd.1 fun he => ?_⟩
    rcases refl_parity_even m x he with h | h
    · exact h0 h
    · exact h1 h
  · rintro ⟨ha, ho⟩
    have hin := stabPart_in_eq_out (rotSub (2 * m + 1) 1) (rotSub_index _ _) ha
    have h1 := one_le_stab_in m x
    have heq := refl_parity_odd m x ho
    refine ⟨?_, ?_⟩ <;> omega

/-- **The mixed orbits are the achiral orbits of odd period**, summed over the
odd divisors. -/
theorem mix_eq_sum_odd :
    Nat.card (Quotient (orbitRel (GF m) (mixSub m))) =
      ∑ d ∈ (2 * m + 1 + 1).divisors.filter Odd,
        numAchiral (X := Fib κF (fun _ => rfl) (2 * m + 1) d) (rotSub (2 * m + 1) 1)
          (Subgroup.normal_of_index_eq_two (rotSub_index _ _)) := by
  rw [card_orbits_eq_sum_fibers (fun y : mixSub m => perF m y.1)
    (fun g y => speriod_smul (2 * m + 1) _ (MonoidHom.id _) 1 (r 1) rfl rfl g y.1.1)
    (2 * m + 1 + 1).divisors fun y => speriod_mem_divisors (2 * m + 1) _ _ _ (r 1) rfl rfl y.1.1,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with hd
  · refine card_orbits_eq_of_surjective (MonoidHom.id (GF m)) (fun g => ⟨g, rfl⟩)
      { toFun := fun y => ⟨⟨y.1.1, y.2⟩, (achiral_subtype_iff _ _ _).2
          ((mem_mixSub_iff m y.1.1).1 y.1.2).1⟩
        invFun := fun z => ⟨⟨z.1.1, (mem_mixSub_iff m z.1.1).2
          ⟨(achiral_subtype_iff _ _ z.1).1 z.2, by
            have : perF m z.1.1 = d := z.1.2
            rw [this]; exact hd⟩⟩, z.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } fun _ _ => rfl
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun O => Quotient.inductionOn O fun y => ?_⟩
    have := ((mem_mixSub_iff m y.1.1).1 y.1.2).2
    have hy : perF m y.1.1 = d := y.2
    rw [hy] at this
    exact hd this

/-- The odd divisors of `2^a q` (`q` odd) are the divisors of `q`. -/
lemma odd_divisors_eq {k a q : ℕ} (hq : Odd q) (hk : k = 2 ^ a * q) :
    k.divisors.filter Odd = q.divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdk, hk0⟩, hd⟩
    refine ⟨?_, fun h => by subst h; simp at hq⟩
    rw [hk] at hdk
    exact (Nat.Coprime.pow_right a (Nat.coprime_two_right.2 hd)).dvd_of_dvd_mul_left hdk
  · rintro ⟨hdq, hq0⟩
    refine ⟨⟨hk ▸ dvd_mul_of_dvd_right hdq _, by rw [hk]; positivity⟩, hq.of_dvd_nat hdq⟩

/-- **The mixed class**: `M = 2^((q + 1)/2)`, with `q` the odd part of `k`. -/
theorem mix_count {a q : ℕ} (hq : Odd q) (hk : 2 * m + 1 + 1 = 2 ^ a * q) :
    Nat.card (Quotient (orbitRel (GF m) (mixSub m))) = 2 ^ ((q + 1) / 2) := by
  rw [mix_eq_sum_odd, odd_divisors_eq hq hk]
  have hqd : ∀ d ∈ q.divisors, d ∣ 2 * m + 1 + 1 := fun d hd =>
    hk ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors hd) _
  have heach : ∀ d ∈ q.divisors,
      numAchiral (X := Fib κF (fun _ => rfl) (2 * m + 1) d) (rotSub (2 * m + 1) 1)
        (Subgroup.normal_of_index_eq_two (rotSub_index _ _)) = primFA (d - 1) := by
    intro d hd
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := Nat.pos_of_mem_divisors hd; omega⟩
    rw [Nat.add_sub_cancel]
    exact types_achiral κF (fun _ => rfl) (fun _ _ => rfl) (hqd _ hd)
  rw [Finset.sum_congr rfl heach]
  obtain ⟨t, rfl⟩ := hq
  have h := achF_eq_sum_primFA (2 * t)
  have hA := flips_achiral (2 * t)
  rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega] at *
  rw [← h]
  have hne : ¬ Even (2 * t + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨t, rfl⟩
  simp only [hne, ↓reduceIte] at hA
  rw [show (2 * t + 1) / 2 + 1 = t + 1 by omega] at hA
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * t + 1) hA


/-- **The three classes of achiral non-polar stacks, for every even period**
`k = 2m + 2 = 2^a q` (`q` odd): through layers `T = 2^(k/2) − 2^((q−1)/2)`,
between layers `B = 2^(k/2 − 1) − 2^((q−1)/2)`, mixed `M = 2^((q+1)/2)`. -/
theorem classes_closed {a q : ℕ} (hq : Odd q) (hk : 2 * m + 1 + 1 = 2 ^ a * q) :
    Nat.card (Quotient (orbitRel (GF m) (clsSub m 0))) + 2 ^ ((q - 1) / 2) = 2 ^ (m + 1) ∧
      Nat.card (Quotient (orbitRel (GF m) (clsSub m 1))) + 2 ^ ((q - 1) / 2) = 2 ^ m ∧
      Nat.card (Quotient (orbitRel (GF m) (mixSub m))) = 2 ^ ((q + 1) / 2) := by
  have hM := mix_count m hq hk
  have hT := through_count m
  have hB := between_count m
  have h2 : 2 ^ ((q + 1) / 2) = 2 * 2 ^ ((q - 1) / 2) := by
    obtain ⟨t, rfl⟩ := hq
    rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1 - 1) / 2 = t by omega, pow_succ]
    ring
  rw [hM, h2] at hT hB
  refine ⟨?_, ?_, hM⟩
  · rw [pow_succ] at hT
    omega
  · rw [pow_succ] at hB
    omega

/-- At `k = 12 = 4 · 3`: `62` through, `30` between, `4` mixed (checked against
a direct enumeration). -/
example : Nat.card (Quotient (orbitRel (GF 5) (clsSub 5 0))) = 62 ∧
    Nat.card (Quotient (orbitRel (GF 5) (clsSub 5 1))) = 30 ∧
    Nat.card (Quotient (orbitRel (GF 5) (mixSub 5))) = 4 := by
  obtain ⟨h1, h2, h3⟩ := classes_closed 5 (a := 2) (q := 3) ⟨1, rfl⟩ rfl
  norm_num at h1 h2 h3
  omega

end F

/-- info: 'Strata.Test.Necklaces.classes_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classes_closed

end Strata.Test.Necklaces
