module

public import Test.NecklaceForms
public import Strata.Framework.OrbitCount
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Test: primitive periodic stacks

A periodic stack of length `k` repeats with a **minimal period** `d ∣ k`
(the least number of steps of the rotation that fixes it). The stacks of
minimal period `k` are the **primitive** ones, which Salzmann et al.
(Acta Cryst. A82, 2026, Table 1) count. This file splits the orbits of
stacks of length `k` by the minimal period.

## Main definitions

- `word c`: the atom of a chain at each position of the period.
- `period c`: the minimal period of a chain under the one-step rotation.

## Main results

- `word_rot_iterate`: `m` rotation steps shift the word by `m`.
- `period_smul`: the minimal period is invariant under the whole group.
- `period_dvd`: it divides the length.
- **`card_orbits_eq_sum_period`**: the orbits of stacks of length `k` are
  the orbits of stacks of minimal period `d`, summed over `d ∣ k`.
- **`card_orbits_fiber_eq`**: stacks of length `k` and minimal period `d`
  have as many orbits (under the group of period `k`) as the primitive
  stacks of length `d` (under the group of period `d`): repeating a stack
  is a bijection, compatible with `D_k → D_d` (`extend`, `restrict`,
  `dihRed`, `Framework/OrbitCount.lean`).
- **`bracelets_eq_sum_prim`**, **`necklaces_eq_sum_prim`**:
  `B(k) = Σ_{d ∣ k} B_prim(d)` and `N(k) = Σ_{d ∣ k} N_prim(d)`.
- **`primBracelets_moebius`**, **`primNecklaces_moebius`**: the primitive
  counts by Möbius inversion.
- **`primBracelets_table`**, **`primNecklaces_table`**: the two lines of
  Salzmann et al.'s Table 1 (OEIS A000046, A000048) for `k = 1, …, 15`.
-/

@[expose] public section

namespace Strata.Test.Necklaces

open Strata Strata.Framework Function DihedralGroup MulAction

section OneLength

variable (n : ℕ) (H : Type) [Group H] (ρ : H →* DihedralGroup (n + 1))

/-- The layer action of a periodic spec on its own period is `D_{n+1}`. -/
lemma periodic_layerAct (t : (periodicSpec n H ρ).K) :
    ((periodicSpec n H ρ).layerAct (n + 1) t : Equiv.Perm (ZMod (n + 1))) =
      dihPerm (n + 1) (ρ t.1) := by
  ext y
  simp [periodicSpec, layerDih, dihAct]
  rfl

/-- The word of a chain: its atom at each position of the period. -/
def word (c : (periodicSpec n H ρ).Chain (n + 1)) : ZMod (n + 1) → Bool :=
  fun x => c.rows x (site0 n H ρ)

lemma word_injective : Injective (word n H ρ) := fun c d h =>
  ColumnarSpec.Chain.ext fun i j => by
    rw [eq_site0 n H ρ j]
    exact congrFun h i

/-- The action on words: permute the positions, then act on the atoms. -/
lemma word_smul (g : (periodicSpec n H ρ).P × (periodicSpec n H ρ).K)
    (c : (periodicSpec n H ρ).Chain (n + 1)) (x : ZMod (n + 1)) :
    word n H ρ (g • c) x =
      involutionHom (Equiv.swap false true) (Equiv.swap_mul_self false true) g.2.2
        (word n H ρ c (((periodicSpec n H ρ).layerAct (n + 1) g.2)⁻¹ x)) := by
  unfold word
  show (periodicSpec n H ρ).atomAct g.2 (c.rows _
    (((periodicSpec n H ρ).colAct g.1)⁻¹ (site0 n H ρ))) = _
  rw [eq_site0 n H ρ (((periodicSpec n H ρ).colAct g.1)⁻¹ (site0 n H ρ))]
  rfl

/-- The inverse layer action, as a map of `ZMod (n + 1)`. -/
lemma layerAct_inv_apply (t : (periodicSpec n H ρ).K) (x : ZMod (n + 1)) :
    ((periodicSpec n H ρ).layerAct (n + 1) t)⁻¹ x = (dihPerm (n + 1) (ρ t.1))⁻¹ x := by
  rw [← periodic_layerAct]
  rfl

variable (rot : H) (hrot : ρ rot = r 1)

/-- The one-step rotation, as an element of the group. -/
def rotElt : (periodicSpec n H ρ).P × (periodicSpec n H ρ).K := (1, (rot, 1))

include hrot in
/-- **`m` rotation steps shift the word by `m`.** -/
lemma word_rot_iterate (m : ℕ) (c : (periodicSpec n H ρ).Chain (n + 1)) (x : ZMod (n + 1)) :
    word n H ρ ((rotElt n H ρ rot • ·)^[m] c) x = word n H ρ c (x - m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', word_smul, layerAct_inv_apply, ih,
      show (rotElt n H ρ rot).2.2 = 1 from rfl, involutionHom_one, Equiv.Perm.one_apply,
      show (rotElt n H ρ rot).2.1 = rot from rfl, hrot]
    congr 1
    simp [dihPerm, Equiv.Perm.inv_def]
    ring

/-- The minimal period of a chain under the one-step rotation. -/
noncomputable def period (c : (periodicSpec n H ρ).Chain (n + 1)) : ℕ :=
  minimalPeriod (rotElt n H ρ rot • ·) c

include hrot in
/-- A chain is fixed by `m` rotation steps iff its word is `m`-periodic. -/
lemma isPeriodicPt_rot_iff (m : ℕ) (c : (periodicSpec n H ρ).Chain (n + 1)) :
    IsPeriodicPt (rotElt n H ρ rot • ·) m c ↔ ∀ x, word n H ρ c (x + m) = word n H ρ c x := by
  constructor
  · intro h x
    have := congrFun (congrArg (word n H ρ) h) (x + m)
    rw [word_rot_iterate n H ρ rot hrot, add_sub_cancel_right] at this
    exact this.symm
  · intro h
    apply word_injective n H ρ
    funext x
    rw [word_rot_iterate n H ρ rot hrot, ← h (x - m), sub_add_cancel]

include hrot in
/-- **The minimal period is invariant under the whole group**: a rotation or
a reflection of the positions, and a colour swap, preserve periodicity. -/
lemma period_smul (g : (periodicSpec n H ρ).P × (periodicSpec n H ρ).K)
    (c : (periodicSpec n H ρ).Chain (n + 1)) :
    period n H ρ rot (g • c) = period n H ρ rot c := by
  unfold period
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro m
  rw [isPeriodicPt_rot_iff n H ρ rot hrot, isPeriodicPt_rot_iff n H ρ rot hrot]
  simp only [word_smul, layerAct_inv_apply, EmbeddingLike.apply_eq_iff_eq]
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ : (∃ i, ρ g.2.1 = r i) ∨ ∃ i, ρ g.2.1 = sr i := by
    rcases ρ g.2.1 with i | i
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · have hT : ∀ y, (dihPerm (n + 1) (r i))⁻¹ y = y - i := fun y => by
      simp [dihPerm, Equiv.Perm.inv_def, sub_eq_add_neg]
    simp only [hi, hT]
    constructor
    · intro h y
      have := h (y + i)
      rwa [show y + i + m - i = y + m by ring, add_sub_cancel_right] at this
    · intro h x
      rw [show x + m - i = (x - i) + m by ring]
      exact h (x - i)
  · have hT : ∀ y, (dihPerm (n + 1) (sr i))⁻¹ y = -y - i := fun y => by
      rw [Equiv.Perm.inv_eq_iff_eq]
      simp [dihPerm]
    simp only [hi, hT]
    constructor
    · intro h y
      have := h (-y - i - m)
      rw [show -(-y - i - m + m) - i = y by ring, show -(-y - i - m) - i = y + m by ring] at this
      exact this.symm
    · intro h x
      rw [show -(x + m) - i = (-x - i - m) by ring]
      have := h (-x - i - m)
      rw [sub_add_cancel] at this
      exact this.symm

include hrot in
/-- **The minimal period divides the length** (`k` steps are the identity). -/
lemma period_dvd (c : (periodicSpec n H ρ).Chain (n + 1)) : period n H ρ rot c ∣ n + 1 := by
  apply IsPeriodicPt.minimalPeriod_dvd
  rw [isPeriodicPt_rot_iff n H ρ rot hrot]
  intro x
  rw [show ((n + 1 : ℕ) : ZMod (n + 1)) = 0 from ZMod.natCast_self _, add_zero]

include hrot in
lemma period_mem_divisors (c : (periodicSpec n H ρ).Chain (n + 1)) :
    period n H ρ rot c ∈ (n + 1).divisors :=
  Nat.mem_divisors.2 ⟨period_dvd n H ρ rot hrot c, Nat.succ_ne_zero n⟩

/-- The minimal period on the valid chains (all chains here). -/
noncomputable def periodX : (allRows n H ρ).chains (n + 1) → ℕ := fun c => period n H ρ rot c.1

include hrot in
lemma periodX_smul (g : (periodicSpec n H ρ).P × (periodicSpec n H ρ).K)
    (c : (allRows n H ρ).chains (n + 1)) :
    periodX n H ρ rot (g • c) = periodX n H ρ rot c :=
  period_smul n H ρ rot hrot g c.1

include hrot in
/-- **The orbits split by minimal period**: `N(k) = Σ_{d ∣ k} N_d(k)`, where
`N_d(k)` counts the orbits of stacks of length `k` and minimal period `d`. -/
theorem card_orbits_eq_sum_period :
    Nat.card (Quotient (orbitRel ((periodicSpec n H ρ).P × (periodicSpec n H ρ).K)
        ((allRows n H ρ).chains (n + 1)))) =
      ∑ d ∈ (n + 1).divisors, Nat.card (Quotient (orbitRel
        ((periodicSpec n H ρ).P × (periodicSpec n H ρ).K)
        (fiber (periodX n H ρ rot) (periodX_smul n H ρ rot hrot) d))) :=
  card_orbits_eq_sum_fibers _ _ _ fun c => period_mem_divisors n H ρ rot hrot c.1

end OneLength

/-! ## Reduction modulo a divisor -/

lemma dihPerm_inv_r (k : ℕ) (i y : ZMod k) : (dihPerm k (r i))⁻¹ y = y - i := by
  simp [dihPerm, Equiv.Perm.inv_def, sub_eq_add_neg]

lemma dihPerm_inv_sr (k : ℕ) (i y : ZMod k) : (dihPerm k (sr i))⁻¹ y = -y - i := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  simp [dihPerm]

section Reduction

variable {n e : ℕ} (hd : e + 1 ∣ n + 1)

/-- Positions modulo `e + 1`. -/
abbrev red : ZMod (n + 1) →+* ZMod (e + 1) := ZMod.castHom hd (ZMod (e + 1))

/-- **`D_{n+1} → D_{e+1}`**, reducing rotations and reflections modulo `e + 1`. -/
def dihRed : DihedralGroup (n + 1) →* DihedralGroup (e + 1) where
  toFun
    | r i => r (red hd i)
    | sr i => sr (red hd i)
  map_one' := by
    rw [one_def, one_def]
    simp
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;>
      simp [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, map_add, map_sub]

lemma dihRed_surjective : Surjective (dihRed hd) := by
  rintro (j | j) <;> obtain ⟨i, rfl⟩ := ZMod.castHom_surjective hd j
  · exact ⟨r i, rfl⟩
  · exact ⟨sr i, rfl⟩

/-- Reducing commutes with the action on positions. -/
lemma red_dihPerm_inv (h : DihedralGroup (n + 1)) (x : ZMod (n + 1)) :
    (dihPerm (e + 1) (dihRed hd h))⁻¹ (red hd x) = red hd ((dihPerm (n + 1) h)⁻¹ x) := by
  rcases h with i | i
  · show (dihPerm (e + 1) (r (red hd i)))⁻¹ _ = _
    rw [dihPerm_inv_r, dihPerm_inv_r, map_sub]
  · show (dihPerm (e + 1) (sr (red hd i)))⁻¹ _ = _
    rw [dihPerm_inv_sr, dihPerm_inv_sr, map_sub, map_neg]

end Reduction

/-! ## Stacks of minimal period `d` are primitive stacks of length `d` -/

section Transport

variable {n e : ℕ} (hd : e + 1 ∣ n + 1)
  (H : Type) [Group H] (ρ : H →* DihedralGroup (n + 1)) (rot : H) (hrot : ρ rot = r 1)
  (H' : Type) [Group H'] (ρ' : H' →* DihedralGroup (e + 1)) (rot' : H') (hrot' : ρ' rot' = r 1)
  (πH : H →* H') (hπH : Surjective πH) (hρπ : ∀ h, ρ' (πH h) = dihRed hd (ρ h))

/-- The group of period `n + 1` maps onto the group of period `e + 1`. -/
def piG : (periodicSpec n H ρ).P × (periodicSpec n H ρ).K →*
    (periodicSpec e H' ρ').P × (periodicSpec e H' ρ').K :=
  MonoidHom.prodMap (MonoidHom.id (Equiv.Perm (Fin 1)))
    (MonoidHom.prodMap πH (MonoidHom.id (Multiplicative (ZMod 2))))

include hπH in
lemma piG_surjective : Surjective (piG H ρ H' ρ' πH) := by
  rintro ⟨p, h', s⟩
  obtain ⟨h, rfl⟩ := hπH h'
  exact ⟨(p, h, s), rfl⟩

/-- Repeat a stack of length `e + 1` to length `n + 1`. -/
def extend (u : (periodicSpec e H' ρ').Chain (e + 1)) : (periodicSpec n H ρ).Chain (n + 1) :=
  ColumnarSpec.Chain.mk fun x _ => u.rows (red hd x) (site0 e H' ρ')

/-- The first `e + 1` layers of a stack of length `n + 1`. -/
def restrict (c : (periodicSpec n H ρ).Chain (n + 1)) : (periodicSpec e H' ρ').Chain (e + 1) :=
  ColumnarSpec.Chain.mk fun y _ => c.rows ((@ZMod.val (e + 1) y : ℕ) : ZMod (n + 1)) (site0 n H ρ)

lemma word_extend (u : (periodicSpec e H' ρ').Chain (e + 1)) (x : ZMod (n + 1)) :
    word n H ρ (extend hd H ρ H' ρ' u) x = word e H' ρ' u (red hd x) := rfl

lemma word_restrict (c : (periodicSpec n H ρ).Chain (n + 1)) (y : ZMod (e + 1)) :
    word e H' ρ' (restrict H ρ H' ρ' c) y = word n H ρ c ((ZMod.val y : ℕ) : ZMod (n + 1)) :=
  rfl

lemma restrict_extend (u : (periodicSpec e H' ρ').Chain (e + 1)) :
    restrict H ρ H' ρ' (extend hd H ρ H' ρ' u) = u := by
  apply word_injective e H' ρ'
  funext y
  rw [word_restrict, word_extend, map_natCast, ZMod.natCast_zmod_val]

include hrot in
/-- A stack that repeats after `e + 1` layers is the repetition of its first
`e + 1` layers. -/
lemma extend_restrict (c : (periodicSpec n H ρ).Chain (n + 1))
    (hc : IsPeriodicPt (rotElt n H ρ rot • ·) (e + 1) c) :
    extend hd H ρ H' ρ' (restrict H ρ H' ρ' c) = c := by
  rw [isPeriodicPt_rot_iff n H ρ rot hrot] at hc
  have hq : ∀ (q : ℕ) (y : ZMod (n + 1)), word n H ρ c (y + (q * (e + 1) : ℕ)) = word n H ρ c y := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro y
      rw [show ((q + 1) * (e + 1) : ℕ) = q * (e + 1) + (e + 1) by ring, Nat.cast_add, ← add_assoc,
        hc, ih]
  apply word_injective n H ρ
  funext x
  rw [word_extend, word_restrict, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Nat.mod_add_div (ZMod.val x) (e + 1), mul_comm,
    Nat.cast_add]
  exact (hq _ _).symm

include hrot hrot' in
/-- **Repeating preserves the minimal period.** -/
lemma period_extend (u : (periodicSpec e H' ρ').Chain (e + 1)) :
    period n H ρ rot (extend hd H ρ H' ρ' u) = period e H' ρ' rot' u := by
  unfold period
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro m
  rw [isPeriodicPt_rot_iff n H ρ rot hrot, isPeriodicPt_rot_iff e H' ρ' rot' hrot']
  simp only [word_extend, map_add, map_natCast]
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := ZMod.castHom_surjective hd y
    exact h x
  · intro h x
    exact h _

include hρπ in
/-- **Repeating is equivariant** along `piG`. -/
lemma extend_smul (g : (periodicSpec n H ρ).P × (periodicSpec n H ρ).K)
    (u : (periodicSpec e H' ρ').Chain (e + 1)) :
    extend hd H ρ H' ρ' (piG H ρ H' ρ' πH g • u) = g • extend hd H ρ H' ρ' u := by
  apply word_injective n H ρ
  funext x
  rw [word_extend, word_smul, word_smul, layerAct_inv_apply, layerAct_inv_apply, word_extend,
    show (piG H ρ H' ρ' πH g).2.2 = g.2.2 from rfl,
    show (piG H ρ H' ρ' πH g).2.1 = πH g.2.1 from rfl, hρπ, red_dihPerm_inv]

lemma isPeriodicPt_of_period (c : (periodicSpec n H ρ).Chain (n + 1))
    (hc : period n H ρ rot c = e + 1) : IsPeriodicPt (rotElt n H ρ rot • ·) (e + 1) c :=
  hc ▸ isPeriodicPt_minimalPeriod _ _

include hd hrot hrot' in
lemma period_restrict (c : (periodicSpec n H ρ).Chain (n + 1)) (hc : period n H ρ rot c = e + 1) :
    period e H' ρ' rot' (restrict H ρ H' ρ' c) = e + 1 := by
  rw [← period_extend hd H ρ rot hrot H' ρ' rot' hrot',
    extend_restrict hd H ρ rot hrot H' ρ' c (isPeriodicPt_of_period H ρ rot c hc), hc]

include hd in
/-- **Stacks of length `n + 1` and minimal period `e + 1` are the primitive
stacks of length `e + 1`.** -/
def fiberEquiv :
    fiber (periodX n H ρ rot) (periodX_smul n H ρ rot hrot) (e + 1) ≃
      fiber (periodX e H' ρ' rot') (periodX_smul e H' ρ' rot' hrot') (e + 1) where
  toFun c := ⟨⟨restrict H ρ H' ρ' c.1.1, fun _ => trivial⟩,
    period_restrict hd H ρ rot hrot H' ρ' rot' hrot' c.1.1 c.2⟩
  invFun u := ⟨⟨extend hd H ρ H' ρ' u.1.1, fun _ => trivial⟩,
    (period_extend hd H ρ rot hrot H' ρ' rot' hrot' u.1.1).trans u.2⟩
  left_inv c := Subtype.ext (Subtype.ext
    (extend_restrict hd H ρ rot hrot H' ρ' c.1.1 (isPeriodicPt_of_period H ρ rot c.1.1 c.2)))
  right_inv u := Subtype.ext (Subtype.ext (restrict_extend hd H ρ H' ρ' u.1.1))

include hρπ hπH in
/-- **The orbit counts agree**: stacks of length `n + 1` and minimal period
`e + 1`, under the group of period `n + 1`, have as many orbits as the
primitive stacks of length `e + 1` under the group of period `e + 1`. -/
theorem card_orbits_fiber_eq :
    Nat.card (Quotient (orbitRel ((periodicSpec n H ρ).P × (periodicSpec n H ρ).K)
        (fiber (periodX n H ρ rot) (periodX_smul n H ρ rot hrot) (e + 1)))) =
      Nat.card (Quotient (orbitRel ((periodicSpec e H' ρ').P × (periodicSpec e H' ρ').K)
        (fiber (periodX e H' ρ' rot') (periodX_smul e H' ρ' rot' hrot') (e + 1)))) := by
  refine card_orbits_eq_of_surjective (piG H ρ H' ρ' πH) (piG_surjective H ρ H' ρ' πH hπH)
    (fiberEquiv hd H ρ rot hrot H' ρ' rot' hrot') fun g c => ?_
  apply Subtype.ext
  apply Subtype.ext
  show restrict H ρ H' ρ' (g • c.1.1) = piG H ρ H' ρ' πH g • restrict H ρ H' ρ' c.1.1
  conv_lhs => rw [← extend_restrict hd H ρ rot hrot H' ρ' c.1.1
    (isPeriodicPt_of_period H ρ rot c.1.1 c.2), ← extend_smul hd H ρ H' ρ' πH hρπ]
  exact restrict_extend hd H ρ H' ρ' _

end Transport

/-! ## Bracelets and necklaces: total = sum of primitive counts -/

/-- The number of **primitive** binary bracelets of length `e + 1` (minimal
period `e + 1`), colours interchangeable. -/
noncomputable abbrev primBracelets (e : ℕ) : ℕ :=
  Nat.card (Quotient (orbitRel ((braceletSpec e).P × (braceletSpec e).K)
    (fiber (periodX e (DihedralGroup (e + 1)) (MonoidHom.id _) (r 1))
      (periodX_smul e _ _ (r 1) rfl) (e + 1))))

/-- The number of **primitive** binary necklaces of length `e + 1`, colours
interchangeable. -/
noncomputable abbrev primNecklaces (e : ℕ) : ℕ :=
  Nat.card (Quotient (orbitRel ((necklaceSpec e).P × (necklaceSpec e).K)
    (fiber (periodX e (Multiplicative (ZMod (e + 1))) (rotHom (e + 1))
        (Multiplicative.ofAdd 1))
      (periodX_smul e _ _ (Multiplicative.ofAdd 1) rfl) (e + 1))))

/-- `ℤ/(n+1) → ℤ/(e+1)` on the rotations. -/
def rotRed {n e : ℕ} (hd : e + 1 ∣ n + 1) :
    Multiplicative (ZMod (n + 1)) →* Multiplicative (ZMod (e + 1)) :=
  (red hd).toAddMonoidHom.toMultiplicative

lemma rotRed_surjective {n e : ℕ} (hd : e + 1 ∣ n + 1) : Surjective (rotRed hd) := fun y => by
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective hd (Multiplicative.toAdd y)
  exact ⟨Multiplicative.ofAdd x, hx⟩

/-- **Every bracelet is a repeated primitive bracelet**:
`B(k) = Σ_{d ∣ k} B_prim(d)`. -/
theorem bracelets_eq_sum_prim (n : ℕ) :
    bracelets n = ∑ d ∈ (n + 1).divisors, primBracelets (d - 1) := by
  rw [bracelets, card_orbits_eq_sum_period n _ _ (r 1) rfl]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 :=
    ⟨d - 1, by have := Nat.pos_of_mem_divisors hd; omega⟩
  rw [Nat.add_sub_cancel]
  exact card_orbits_fiber_eq (Nat.dvd_of_mem_divisors hd) _ _ (r 1) rfl _ _ (r 1) rfl
    (dihRed (Nat.dvd_of_mem_divisors hd)) (dihRed_surjective _) fun _ => rfl

/-- **Every necklace is a repeated primitive necklace**:
`N(k) = Σ_{d ∣ k} N_prim(d)`. -/
theorem necklaces_eq_sum_prim (n : ℕ) :
    necklaces n = ∑ d ∈ (n + 1).divisors, primNecklaces (d - 1) := by
  rw [necklaces, card_orbits_eq_sum_period n _ _ (Multiplicative.ofAdd 1) rfl]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 :=
    ⟨d - 1, by have := Nat.pos_of_mem_divisors hd; omega⟩
  rw [Nat.add_sub_cancel]
  exact card_orbits_fiber_eq (Nat.dvd_of_mem_divisors hd) _ _ (Multiplicative.ofAdd 1) rfl _ _
    (Multiplicative.ofAdd 1) rfl (rotRed (Nat.dvd_of_mem_divisors hd)) (rotRed_surjective _)
    fun _ => rfl

/-! ## Möbius inversion -/

/-- **Primitive bracelets by Möbius inversion**:
`B_prim(k) = Σ_{ab = k} μ(a) B(b)`. -/
theorem primBracelets_moebius (k : ℕ) (hk : 0 < k) :
    (primBracelets (k - 1) : ℤ) =
      ∑ x ∈ k.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * (bracelets (x.2 - 1) : ℤ) := by
  refine ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := fun d => (primBracelets (d - 1) : ℤ))
    (g := fun k => (bracelets (k - 1) : ℤ))).1 (fun m hm => ?_) k hk).symm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, bracelets_eq_sum_prim, Nat.cast_sum]

/-- **Primitive necklaces by Möbius inversion**:
`N_prim(k) = Σ_{ab = k} μ(a) N(b)`. -/
theorem primNecklaces_moebius (k : ℕ) (hk : 0 < k) :
    (primNecklaces (k - 1) : ℤ) =
      ∑ x ∈ k.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * (necklaces (x.2 - 1) : ℤ) := by
  refine ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := fun d => (primNecklaces (d - 1) : ℤ))
    (g := fun k => (necklaces (k - 1) : ℤ))).1 (fun m hm => ?_) k hk).symm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, necklaces_eq_sum_prim, Nat.cast_sum]

/-! ## Values for `k = 1, …, 15` against Salzmann et al., Table 1

The totals come from the closed forms (`Test/NecklaceForms.lean`); the
primitive counts follow from `N(k) = Σ_{d ∣ k} N_prim(d)`, one `k` at a time.
The proofs are generated uniformly, so some `simp` arguments go unused. -/

section Values

set_option linter.unusedSimpArgs false

theorem bracelets_val_1 : bracelets 0 = 1 := by
  have h : bracelets 0 * (4 * (0 + 1)) = 4 := (bracelets_closed 0).trans (by decide)
  omega

theorem bracelets_val_2 : bracelets 1 = 2 := by
  have h : bracelets 1 * (4 * (1 + 1)) = 16 := (bracelets_closed 1).trans (by decide)
  omega

theorem bracelets_val_3 : bracelets 2 = 2 := by
  have h : bracelets 2 * (4 * (2 + 1)) = 24 := (bracelets_closed 2).trans (by decide)
  omega

theorem bracelets_val_4 : bracelets 3 = 4 := by
  have h : bracelets 3 * (4 * (3 + 1)) = 64 := (bracelets_closed 3).trans (by decide)
  omega

theorem bracelets_val_5 : bracelets 4 = 4 := by
  have h : bracelets 4 * (4 * (4 + 1)) = 80 := (bracelets_closed 4).trans (by decide)
  omega

theorem bracelets_val_6 : bracelets 5 = 8 := by
  have h : bracelets 5 * (4 * (5 + 1)) = 192 := (bracelets_closed 5).trans (by decide)
  omega

theorem bracelets_val_7 : bracelets 6 = 9 := by
  have h : bracelets 6 * (4 * (6 + 1)) = 252 := (bracelets_closed 6).trans (by decide)
  omega

theorem bracelets_val_8 : bracelets 7 = 18 := by
  have h : bracelets 7 * (4 * (7 + 1)) = 576 := (bracelets_closed 7).trans (by decide)
  omega

theorem bracelets_val_9 : bracelets 8 = 23 := by
  have h : bracelets 8 * (4 * (8 + 1)) = 828 := (bracelets_closed 8).trans (by decide)
  omega

theorem bracelets_val_10 : bracelets 9 = 44 := by
  have h : bracelets 9 * (4 * (9 + 1)) = 1760 := (bracelets_closed 9).trans (by decide)
  omega

theorem bracelets_val_11 : bracelets 10 = 63 := by
  have h : bracelets 10 * (4 * (10 + 1)) = 2772 := (bracelets_closed 10).trans (by decide)
  omega

theorem bracelets_val_12 : bracelets 11 = 122 := by
  have h : bracelets 11 * (4 * (11 + 1)) = 5856 := (bracelets_closed 11).trans (by decide)
  omega

theorem bracelets_val_13 : bracelets 12 = 190 := by
  have h : bracelets 12 * (4 * (12 + 1)) = 9880 := (bracelets_closed 12).trans (by decide)
  omega

theorem bracelets_val_14 : bracelets 13 = 362 := by
  have h : bracelets 13 * (4 * (13 + 1)) = 20272 := (bracelets_closed 13).trans (by decide)
  omega

theorem bracelets_val_15 : bracelets 14 = 612 := by
  have h : bracelets 14 * (4 * (14 + 1)) = 36720 := (bracelets_closed 14).trans (by decide)
  omega

theorem primBracelets_val_1 : primBracelets 0 = 1 := by
  have h := bracelets_eq_sum_prim 0
  rw [bracelets_val_1, show Nat.divisors (0 + 1) = ({1} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  omega

theorem primBracelets_val_2 : primBracelets 1 = 1 := by
  have h := bracelets_eq_sum_prim 1
  rw [bracelets_val_2, show Nat.divisors (1 + 1) = ({1, 2} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1] at h
  omega

theorem primBracelets_val_3 : primBracelets 2 = 1 := by
  have h := bracelets_eq_sum_prim 2
  rw [bracelets_val_3, show Nat.divisors (2 + 1) = ({1, 3} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1] at h
  omega

theorem primBracelets_val_4 : primBracelets 3 = 2 := by
  have h := bracelets_eq_sum_prim 3
  rw [bracelets_val_4, show Nat.divisors (3 + 1) = ({1, 2, 4} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1, primBracelets_val_2] at h
  omega

theorem primBracelets_val_5 : primBracelets 4 = 3 := by
  have h := bracelets_eq_sum_prim 4
  rw [bracelets_val_5, show Nat.divisors (4 + 1) = ({1, 5} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1] at h
  omega

theorem primBracelets_val_6 : primBracelets 5 = 5 := by
  have h := bracelets_eq_sum_prim 5
  rw [bracelets_val_6, show Nat.divisors (5 + 1) = ({1, 2, 3, 6} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1, primBracelets_val_2, primBracelets_val_3] at h
  omega

theorem primBracelets_val_7 : primBracelets 6 = 8 := by
  have h := bracelets_eq_sum_prim 6
  rw [bracelets_val_7, show Nat.divisors (6 + 1) = ({1, 7} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1] at h
  omega

theorem primBracelets_val_8 : primBracelets 7 = 14 := by
  have h := bracelets_eq_sum_prim 7
  rw [bracelets_val_8, show Nat.divisors (7 + 1) = ({1, 2, 4, 8} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1, primBracelets_val_2, primBracelets_val_4] at h
  omega

theorem primBracelets_val_9 : primBracelets 8 = 21 := by
  have h := bracelets_eq_sum_prim 8
  rw [bracelets_val_9, show Nat.divisors (8 + 1) = ({1, 3, 9} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1, primBracelets_val_3] at h
  omega

theorem primBracelets_val_10 : primBracelets 9 = 39 := by
  have h := bracelets_eq_sum_prim 9
  rw [bracelets_val_10, show Nat.divisors (9 + 1) = ({1, 2, 5, 10} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1, primBracelets_val_2, primBracelets_val_5] at h
  omega

theorem primBracelets_val_11 : primBracelets 10 = 62 := by
  have h := bracelets_eq_sum_prim 10
  rw [bracelets_val_11, show Nat.divisors (10 + 1) = ({1, 11} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1] at h
  omega

theorem primBracelets_val_12 : primBracelets 11 = 112 := by
  have h := bracelets_eq_sum_prim 11
  rw [bracelets_val_12, show Nat.divisors (11 + 1) = ({1, 2, 3, 4, 6, 12} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1, primBracelets_val_2, primBracelets_val_3, primBracelets_val_4, primBracelets_val_6] at h
  omega

theorem primBracelets_val_13 : primBracelets 12 = 189 := by
  have h := bracelets_eq_sum_prim 12
  rw [bracelets_val_13, show Nat.divisors (12 + 1) = ({1, 13} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1] at h
  omega

theorem primBracelets_val_14 : primBracelets 13 = 352 := by
  have h := bracelets_eq_sum_prim 13
  rw [bracelets_val_14, show Nat.divisors (13 + 1) = ({1, 2, 7, 14} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1, primBracelets_val_2, primBracelets_val_7] at h
  omega

theorem primBracelets_val_15 : primBracelets 14 = 607 := by
  have h := bracelets_eq_sum_prim 14
  rw [bracelets_val_15, show Nat.divisors (14 + 1) = ({1, 3, 5, 15} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primBracelets_val_1, primBracelets_val_3, primBracelets_val_5] at h
  omega

theorem necklaces_val_1 : necklaces 0 = 1 := by
  have h : necklaces 0 * (2 * (0 + 1)) = 2 := (necklaces_closed 0).trans (by decide)
  omega

theorem necklaces_val_2 : necklaces 1 = 2 := by
  have h : necklaces 1 * (2 * (1 + 1)) = 8 := (necklaces_closed 1).trans (by decide)
  omega

theorem necklaces_val_3 : necklaces 2 = 2 := by
  have h : necklaces 2 * (2 * (2 + 1)) = 12 := (necklaces_closed 2).trans (by decide)
  omega

theorem necklaces_val_4 : necklaces 3 = 4 := by
  have h : necklaces 3 * (2 * (3 + 1)) = 32 := (necklaces_closed 3).trans (by decide)
  omega

theorem necklaces_val_5 : necklaces 4 = 4 := by
  have h : necklaces 4 * (2 * (4 + 1)) = 40 := (necklaces_closed 4).trans (by decide)
  omega

theorem necklaces_val_6 : necklaces 5 = 8 := by
  have h : necklaces 5 * (2 * (5 + 1)) = 96 := (necklaces_closed 5).trans (by decide)
  omega

theorem necklaces_val_7 : necklaces 6 = 10 := by
  have h : necklaces 6 * (2 * (6 + 1)) = 140 := (necklaces_closed 6).trans (by decide)
  omega

theorem necklaces_val_8 : necklaces 7 = 20 := by
  have h : necklaces 7 * (2 * (7 + 1)) = 320 := (necklaces_closed 7).trans (by decide)
  omega

theorem necklaces_val_9 : necklaces 8 = 30 := by
  have h : necklaces 8 * (2 * (8 + 1)) = 540 := (necklaces_closed 8).trans (by decide)
  omega

theorem necklaces_val_10 : necklaces 9 = 56 := by
  have h : necklaces 9 * (2 * (9 + 1)) = 1120 := (necklaces_closed 9).trans (by decide)
  omega

theorem necklaces_val_11 : necklaces 10 = 94 := by
  have h : necklaces 10 * (2 * (10 + 1)) = 2068 := (necklaces_closed 10).trans (by decide)
  omega

theorem necklaces_val_12 : necklaces 11 = 180 := by
  have h : necklaces 11 * (2 * (11 + 1)) = 4320 := (necklaces_closed 11).trans (by decide)
  omega

theorem necklaces_val_13 : necklaces 12 = 316 := by
  have h : necklaces 12 * (2 * (12 + 1)) = 8216 := (necklaces_closed 12).trans (by decide)
  omega

theorem necklaces_val_14 : necklaces 13 = 596 := by
  have h : necklaces 13 * (2 * (13 + 1)) = 16688 := (necklaces_closed 13).trans (by decide)
  omega

theorem necklaces_val_15 : necklaces 14 = 1096 := by
  have h : necklaces 14 * (2 * (14 + 1)) = 32880 := (necklaces_closed 14).trans (by decide)
  omega

theorem primNecklaces_val_1 : primNecklaces 0 = 1 := by
  have h := necklaces_eq_sum_prim 0
  rw [necklaces_val_1, show Nat.divisors (0 + 1) = ({1} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  omega

theorem primNecklaces_val_2 : primNecklaces 1 = 1 := by
  have h := necklaces_eq_sum_prim 1
  rw [necklaces_val_2, show Nat.divisors (1 + 1) = ({1, 2} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1] at h
  omega

theorem primNecklaces_val_3 : primNecklaces 2 = 1 := by
  have h := necklaces_eq_sum_prim 2
  rw [necklaces_val_3, show Nat.divisors (2 + 1) = ({1, 3} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1] at h
  omega

theorem primNecklaces_val_4 : primNecklaces 3 = 2 := by
  have h := necklaces_eq_sum_prim 3
  rw [necklaces_val_4, show Nat.divisors (3 + 1) = ({1, 2, 4} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1, primNecklaces_val_2] at h
  omega

theorem primNecklaces_val_5 : primNecklaces 4 = 3 := by
  have h := necklaces_eq_sum_prim 4
  rw [necklaces_val_5, show Nat.divisors (4 + 1) = ({1, 5} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1] at h
  omega

theorem primNecklaces_val_6 : primNecklaces 5 = 5 := by
  have h := necklaces_eq_sum_prim 5
  rw [necklaces_val_6, show Nat.divisors (5 + 1) = ({1, 2, 3, 6} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1, primNecklaces_val_2, primNecklaces_val_3] at h
  omega

theorem primNecklaces_val_7 : primNecklaces 6 = 9 := by
  have h := necklaces_eq_sum_prim 6
  rw [necklaces_val_7, show Nat.divisors (6 + 1) = ({1, 7} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1] at h
  omega

theorem primNecklaces_val_8 : primNecklaces 7 = 16 := by
  have h := necklaces_eq_sum_prim 7
  rw [necklaces_val_8, show Nat.divisors (7 + 1) = ({1, 2, 4, 8} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1, primNecklaces_val_2, primNecklaces_val_4] at h
  omega

theorem primNecklaces_val_9 : primNecklaces 8 = 28 := by
  have h := necklaces_eq_sum_prim 8
  rw [necklaces_val_9, show Nat.divisors (8 + 1) = ({1, 3, 9} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1, primNecklaces_val_3] at h
  omega

theorem primNecklaces_val_10 : primNecklaces 9 = 51 := by
  have h := necklaces_eq_sum_prim 9
  rw [necklaces_val_10, show Nat.divisors (9 + 1) = ({1, 2, 5, 10} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1, primNecklaces_val_2, primNecklaces_val_5] at h
  omega

theorem primNecklaces_val_11 : primNecklaces 10 = 93 := by
  have h := necklaces_eq_sum_prim 10
  rw [necklaces_val_11, show Nat.divisors (10 + 1) = ({1, 11} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1] at h
  omega

theorem primNecklaces_val_12 : primNecklaces 11 = 170 := by
  have h := necklaces_eq_sum_prim 11
  rw [necklaces_val_12, show Nat.divisors (11 + 1) = ({1, 2, 3, 4, 6, 12} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1, primNecklaces_val_2, primNecklaces_val_3, primNecklaces_val_4, primNecklaces_val_6] at h
  omega

theorem primNecklaces_val_13 : primNecklaces 12 = 315 := by
  have h := necklaces_eq_sum_prim 12
  rw [necklaces_val_13, show Nat.divisors (12 + 1) = ({1, 13} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1] at h
  omega

theorem primNecklaces_val_14 : primNecklaces 13 = 585 := by
  have h := necklaces_eq_sum_prim 13
  rw [necklaces_val_14, show Nat.divisors (13 + 1) = ({1, 2, 7, 14} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1, primNecklaces_val_2, primNecklaces_val_7] at h
  omega

theorem primNecklaces_val_15 : primNecklaces 14 = 1091 := by
  have h := necklaces_eq_sum_prim 14
  rw [necklaces_val_15, show Nat.divisors (14 + 1) = ({1, 3, 5, 15} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primNecklaces_val_1, primNecklaces_val_3, primNecklaces_val_5] at h
  omega

/-- **Salzmann et al.'s Table 1, first line (OEIS A000046)**: primitive
bracelets (non-polar layers), `k = 1, …, 15`. -/
theorem primBracelets_table :
    (List.range 15).map primBracelets = [1, 1, 1, 2, 3, 5, 8, 14, 21, 39, 62, 112, 189, 352, 607] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, primBracelets_val_1, primBracelets_val_2, primBracelets_val_3, primBracelets_val_4, primBracelets_val_5, primBracelets_val_6, primBracelets_val_7, primBracelets_val_8, primBracelets_val_9, primBracelets_val_10, primBracelets_val_11, primBracelets_val_12, primBracelets_val_13, primBracelets_val_14, primBracelets_val_15]
  rfl

/-- **Salzmann et al.'s Table 1, second line (OEIS A000048)**: primitive
necklaces (polar layers), `k = 1, …, 15`. -/
theorem primNecklaces_table :
    (List.range 15).map primNecklaces = [1, 1, 1, 2, 3, 5, 9, 16, 28, 51, 93, 170, 315, 585, 1091] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, primNecklaces_val_1, primNecklaces_val_2, primNecklaces_val_3, primNecklaces_val_4, primNecklaces_val_5, primNecklaces_val_6, primNecklaces_val_7, primNecklaces_val_8, primNecklaces_val_9, primNecklaces_val_10, primNecklaces_val_11, primNecklaces_val_12, primNecklaces_val_13, primNecklaces_val_14, primNecklaces_val_15]
  rfl

end Values

/-- info: 'Strata.Test.Necklaces.primBracelets_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms primBracelets_table

/-- info: 'Strata.Test.Necklaces.primNecklaces_moebius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms primNecklaces_moebius

end Strata.Test.Necklaces
