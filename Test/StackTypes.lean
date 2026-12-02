module

public import Test.StackChirality
public import Test.NecklacePrimitive
public import Strata.Alphabets.ChiralityTransport

/-!
# Test: orbit types of periodic stacks

The stabilizer of a periodic stack of length `k` in `D_k` is determined, up to
the choice between two classes of reflections, by two data: its **minimal
period** `p ∣ k` (the rotations in the stabilizer are the `k/p` rotations by
multiples of `p`) and whether it is **achiral** (some reflection fixes it).
This file counts the orbits by these types, for every `k`:

* repeating a stack is a bijection between stacks of length `k` and minimal
  period `p` and primitive stacks of length `p`, compatible with `D_k → D_p`
  (as in `Test/NecklacePrimitive.lean`, here for `stackSpec`);
* it preserves chirality (`Alphabets/Chirality.lean`, `achiral_iff_of_map`);
* so the achiral orbits of length `k` split as `A(k) = Σ_{p ∣ k} a(p)`, with
  `a(p)` the achiral primitive orbits of length `p`, and likewise the chiral
  ones; Möbius inversion gives `a` and `c` from the closed forms of
  `Test/StackChirality.lean`.

## Main results

- `card_orbits_eq_sum_speriod`, `card_orbits_sfiber_eq`: the transport of
  `Test/NecklacePrimitive.lean` for `stackSpec`.
- **`types_count`**, **`types_achiral`**, **`types_chiral`**: for every option
  of `D_k` compatible with reducing the period, the orbits of length `k` and
  minimal period `p ∣ k`, and among them the achiral and the chiral ones, are
  as many as the primitive orbits of length `p` (all, achiral, chiral).
- `total_eq_sum_prim`, `totalAch_eq_sum_prim`, `primCount_moebius`,
  `primAch_moebius`: the sums over divisors and their Möbius inversions.
- **`haggs_types_chiral_odd`**: for odd `k`, every Hägg-type stack of every
  period is chiral. For every `k` the period-1 Hägg stacks (`+ + …` and
  `− − …`, the cubic stacking and its twin) form one chiral pair.
- Values of the four counts (all, achiral; non-polar, Hägg type) by period
  for `k ≤ 8`.
-/

@[expose] public section

namespace Strata.Test.Necklaces

open Strata Strata.Framework Strata.Alphabets Function DihedralGroup MulAction

/-! ## One length -/

section SOneLength

variable (n : ℕ) (H : Type) [Group H] (ρ : H →* DihedralGroup (n + 1))
  (κ : H →* Multiplicative (ZMod 2))

/-- The word of a stack: its choice at each position of the period. -/
def sword (c : (stackSpec n H ρ κ).Chain (n + 1)) : ZMod (n + 1) → Bool :=
  fun x => c.rows x (site1 n H ρ κ)

lemma sword_injective : Injective (sword n H ρ κ) := fun c d h =>
  ColumnarSpec.Chain.ext fun i j => by
    rw [eq_site1 n H ρ κ j]
    exact congrFun h i

/-- The action on words: permute the positions, then swap according to `κ`. -/
lemma sword_smul (g : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K)
    (c : (stackSpec n H ρ κ).Chain (n + 1)) (x : ZMod (n + 1)) :
    sword n H ρ κ (g • c) x =
      involutionHom (Equiv.swap false true) (Equiv.swap_mul_self false true) (κ g.2)
        (sword n H ρ κ c (((stackSpec n H ρ κ).layerAct (n + 1) g.2)⁻¹ x)) := by
  unfold sword
  show (stackSpec n H ρ κ).atomAct g.2 (c.rows _
    (((stackSpec n H ρ κ).colAct g.1)⁻¹ (site1 n H ρ κ))) = _
  rw [eq_site1 n H ρ κ (((stackSpec n H ρ κ).colAct g.1)⁻¹ (site1 n H ρ κ))]
  rfl

lemma slayerAct_inv_apply (t : (stackSpec n H ρ κ).K) (x : ZMod (n + 1)) :
    ((stackSpec n H ρ κ).layerAct (n + 1) t)⁻¹ x = (dihPerm (n + 1) (ρ t))⁻¹ x := by
  rw [← stack_layerAct]
  rfl

variable (rot : H) (hrot : ρ rot = r 1) (hκ : κ rot = 1)

/-- The one-step rotation, as an element of the group. -/
def srotElt : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K := (1, rot)

include hrot hκ in
/-- **`m` rotation steps shift the word by `m`.** -/
lemma sword_rot_iterate (m : ℕ) (c : (stackSpec n H ρ κ).Chain (n + 1)) (x : ZMod (n + 1)) :
    sword n H ρ κ ((srotElt n H ρ κ rot • ·)^[m] c) x = sword n H ρ κ c (x - m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', sword_smul, slayerAct_inv_apply, ih,
      show (srotElt n H ρ κ rot).2 = rot from rfl, hκ, involutionHom_one, Equiv.Perm.one_apply,
      hrot]
    congr 1
    simp [dihPerm, Equiv.Perm.inv_def]
    ring

/-- The minimal period of a stack under the one-step rotation. -/
noncomputable def speriod (c : (stackSpec n H ρ κ).Chain (n + 1)) : ℕ :=
  minimalPeriod (srotElt n H ρ κ rot • ·) c

include hrot hκ in
lemma isPeriodicPt_srot_iff (m : ℕ) (c : (stackSpec n H ρ κ).Chain (n + 1)) :
    IsPeriodicPt (srotElt n H ρ κ rot • ·) m c ↔
      ∀ x, sword n H ρ κ c (x + m) = sword n H ρ κ c x := by
  constructor
  · intro h x
    have := congrFun (congrArg (sword n H ρ κ) h) (x + m)
    rw [sword_rot_iterate n H ρ κ rot hrot hκ, add_sub_cancel_right] at this
    exact this.symm
  · intro h
    apply sword_injective n H ρ κ
    funext x
    rw [sword_rot_iterate n H ρ κ rot hrot hκ, ← h (x - m), sub_add_cancel]

include hrot hκ in
/-- **The minimal period is invariant under the whole group.** -/
lemma speriod_smul (g : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K)
    (c : (stackSpec n H ρ κ).Chain (n + 1)) :
    speriod n H ρ κ rot (g • c) = speriod n H ρ κ rot c := by
  unfold speriod
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro m
  rw [isPeriodicPt_srot_iff n H ρ κ rot hrot hκ, isPeriodicPt_srot_iff n H ρ κ rot hrot hκ]
  simp only [sword_smul, slayerAct_inv_apply, EmbeddingLike.apply_eq_iff_eq]
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ : (∃ i, ρ g.2 = r i) ∨ ∃ i, ρ g.2 = sr i := by
    rcases ρ g.2 with i | i
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · simp only [hi, dihPerm_inv_r]
    constructor
    · intro h y
      have := h (y + i)
      rwa [show y + i + m - i = y + m by ring, add_sub_cancel_right] at this
    · intro h x
      rw [show x + m - i = (x - i) + m by ring]
      exact h (x - i)
  · simp only [hi, dihPerm_inv_sr]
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

include hrot hκ in
lemma speriod_dvd (c : (stackSpec n H ρ κ).Chain (n + 1)) : speriod n H ρ κ rot c ∣ n + 1 := by
  apply IsPeriodicPt.minimalPeriod_dvd
  rw [isPeriodicPt_srot_iff n H ρ κ rot hrot hκ]
  intro x
  rw [show ((n + 1 : ℕ) : ZMod (n + 1)) = 0 from ZMod.natCast_self _, add_zero]

include hrot hκ in
lemma speriod_mem_divisors (c : (stackSpec n H ρ κ).Chain (n + 1)) :
    speriod n H ρ κ rot c ∈ (n + 1).divisors :=
  Nat.mem_divisors.2 ⟨speriod_dvd n H ρ κ rot hrot hκ c, Nat.succ_ne_zero n⟩

lemma isPeriodicPt_of_speriod {e : ℕ} (c : (stackSpec n H ρ κ).Chain (n + 1))
    (hc : speriod n H ρ κ rot c = e + 1) : IsPeriodicPt (srotElt n H ρ κ rot • ·) (e + 1) c :=
  hc ▸ isPeriodicPt_minimalPeriod _ _

/-- The minimal period on the valid stacks (all stacks). -/
noncomputable def speriodX : (stackRows n H ρ κ).chains (n + 1) → ℕ :=
  fun c => speriod n H ρ κ rot c.1

include hrot hκ in
lemma speriodX_smul (g : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K)
    (c : (stackRows n H ρ κ).chains (n + 1)) :
    speriodX n H ρ κ rot (g • c) = speriodX n H ρ κ rot c :=
  speriod_smul n H ρ κ rot hrot hκ g c.1

include hrot hκ in
/-- **The orbits split by minimal period.** -/
theorem card_orbits_eq_sum_speriod :
    Nat.card (Quotient (orbitRel ((stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K)
        ((stackRows n H ρ κ).chains (n + 1)))) =
      ∑ d ∈ (n + 1).divisors, Nat.card (Quotient (orbitRel
        ((stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K)
        (fiber (speriodX n H ρ κ rot) (speriodX_smul n H ρ κ rot hrot hκ) d))) :=
  card_orbits_eq_sum_fibers _ _ _ fun c => speriod_mem_divisors n H ρ κ rot hrot hκ c.1

end SOneLength

/-! ## Repetition -/

section STransport

variable {n e : ℕ} (hd : e + 1 ∣ n + 1)
  (H : Type) [Group H] (ρ : H →* DihedralGroup (n + 1)) (κ : H →* Multiplicative (ZMod 2))
  (rot : H) (hrot : ρ rot = r 1) (hκ : κ rot = 1)
  (H' : Type) [Group H'] (ρ' : H' →* DihedralGroup (e + 1)) (κ' : H' →* Multiplicative (ZMod 2))
  (rot' : H') (hrot' : ρ' rot' = r 1) (hκ' : κ' rot' = 1)
  (πH : H →* H') (hπH : Surjective πH) (hρπ : ∀ h, ρ' (πH h) = dihRed hd (ρ h))
  (hκπ : ∀ h, κ' (πH h) = κ h)

/-- The group of period `n + 1` maps onto the group of period `e + 1`. -/
def spiG : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K →*
    (stackSpec e H' ρ' κ').P × (stackSpec e H' ρ' κ').K :=
  MonoidHom.prodMap (MonoidHom.id (Equiv.Perm (Fin 1))) πH

include hπH in
lemma spiG_surjective : Surjective (spiG H ρ κ H' ρ' κ' πH) := by
  rintro ⟨p, h'⟩
  obtain ⟨h, rfl⟩ := hπH h'
  exact ⟨(p, h), rfl⟩

/-- Repeat a stack of length `e + 1` to length `n + 1`. -/
def sextend (u : (stackSpec e H' ρ' κ').Chain (e + 1)) : (stackSpec n H ρ κ).Chain (n + 1) :=
  ColumnarSpec.Chain.mk fun x _ => u.rows (red hd x) (site1 e H' ρ' κ')

/-- The first `e + 1` layers of a stack of length `n + 1`. -/
def srestrict (c : (stackSpec n H ρ κ).Chain (n + 1)) : (stackSpec e H' ρ' κ').Chain (e + 1) :=
  ColumnarSpec.Chain.mk fun y _ =>
    c.rows ((@ZMod.val (e + 1) y : ℕ) : ZMod (n + 1)) (site1 n H ρ κ)

lemma sword_sextend (u : (stackSpec e H' ρ' κ').Chain (e + 1)) (x : ZMod (n + 1)) :
    sword n H ρ κ (sextend hd H ρ κ H' ρ' κ' u) x = sword e H' ρ' κ' u (red hd x) := rfl

lemma sword_srestrict (c : (stackSpec n H ρ κ).Chain (n + 1)) (y : ZMod (e + 1)) :
    sword e H' ρ' κ' (srestrict H ρ κ H' ρ' κ' c) y =
      sword n H ρ κ c ((ZMod.val y : ℕ) : ZMod (n + 1)) :=
  rfl

lemma srestrict_sextend (u : (stackSpec e H' ρ' κ').Chain (e + 1)) :
    srestrict H ρ κ H' ρ' κ' (sextend hd H ρ κ H' ρ' κ' u) = u := by
  apply sword_injective e H' ρ' κ'
  funext y
  rw [sword_srestrict, sword_sextend, map_natCast, ZMod.natCast_zmod_val]

include hrot hκ in
lemma sextend_srestrict (c : (stackSpec n H ρ κ).Chain (n + 1))
    (hc : IsPeriodicPt (srotElt n H ρ κ rot • ·) (e + 1) c) :
    sextend hd H ρ κ H' ρ' κ' (srestrict H ρ κ H' ρ' κ' c) = c := by
  rw [isPeriodicPt_srot_iff n H ρ κ rot hrot hκ] at hc
  have hq : ∀ (q : ℕ) (y : ZMod (n + 1)),
      sword n H ρ κ c (y + (q * (e + 1) : ℕ)) = sword n H ρ κ c y := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro y
      rw [show ((q + 1) * (e + 1) : ℕ) = q * (e + 1) + (e + 1) by ring, Nat.cast_add, ← add_assoc,
        hc, ih]
  apply sword_injective n H ρ κ
  funext x
  rw [sword_sextend, sword_srestrict, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Nat.mod_add_div (ZMod.val x) (e + 1), mul_comm,
    Nat.cast_add]
  exact (hq _ _).symm

include hrot hκ hrot' hκ' in
lemma speriod_sextend (u : (stackSpec e H' ρ' κ').Chain (e + 1)) :
    speriod n H ρ κ rot (sextend hd H ρ κ H' ρ' κ' u) = speriod e H' ρ' κ' rot' u := by
  unfold speriod
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro m
  rw [isPeriodicPt_srot_iff n H ρ κ rot hrot hκ, isPeriodicPt_srot_iff e H' ρ' κ' rot' hrot' hκ']
  simp only [sword_sextend, map_add, map_natCast]
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := ZMod.castHom_surjective hd y
    exact h x
  · intro h x
    exact h _

include hρπ hκπ in
lemma sextend_smul (g : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K)
    (u : (stackSpec e H' ρ' κ').Chain (e + 1)) :
    sextend hd H ρ κ H' ρ' κ' (spiG H ρ κ H' ρ' κ' πH g • u) = g • sextend hd H ρ κ H' ρ' κ' u := by
  apply sword_injective n H ρ κ
  funext x
  rw [sword_sextend, sword_smul, sword_smul, slayerAct_inv_apply, slayerAct_inv_apply,
    sword_sextend, show (spiG H ρ κ H' ρ' κ' πH g).2 = πH g.2 from rfl]
  erw [hκπ g.2, hρπ g.2, red_dihPerm_inv]

include hd hrot hκ hrot' hκ' in
lemma speriod_srestrict (c : (stackSpec n H ρ κ).Chain (n + 1))
    (hc : speriod n H ρ κ rot c = e + 1) :
    speriod e H' ρ' κ' rot' (srestrict H ρ κ H' ρ' κ' c) = e + 1 := by
  rw [← speriod_sextend hd H ρ κ rot hrot hκ H' ρ' κ' rot' hrot' hκ',
    sextend_srestrict hd H ρ κ rot hrot hκ H' ρ' κ' c (isPeriodicPt_of_speriod n H ρ κ rot c hc), hc]

include hd in
/-- **Stacks of length `n + 1` and minimal period `e + 1` are the primitive
stacks of length `e + 1`.** -/
def sfiberEquiv :
    fiber (speriodX n H ρ κ rot) (speriodX_smul n H ρ κ rot hrot hκ) (e + 1) ≃
      fiber (speriodX e H' ρ' κ' rot') (speriodX_smul e H' ρ' κ' rot' hrot' hκ') (e + 1) where
  toFun c := ⟨⟨srestrict H ρ κ H' ρ' κ' c.1.1, fun _ => trivial⟩,
    speriod_srestrict hd H ρ κ rot hrot hκ H' ρ' κ' rot' hrot' hκ' c.1.1 c.2⟩
  invFun u := ⟨⟨sextend hd H ρ κ H' ρ' κ' u.1.1, fun _ => trivial⟩,
    (speriod_sextend hd H ρ κ rot hrot hκ H' ρ' κ' rot' hrot' hκ' u.1.1).trans u.2⟩
  left_inv c := Subtype.ext (Subtype.ext (sextend_srestrict hd H ρ κ rot hrot hκ H' ρ' κ' c.1.1
    (isPeriodicPt_of_speriod n H ρ κ rot c.1.1 c.2)))
  right_inv u := Subtype.ext (Subtype.ext (srestrict_sextend hd H ρ κ H' ρ' κ' u.1.1))

include hρπ hκπ in
lemma sfiberEquiv_smul (g : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K)
    (c : fiber (speriodX n H ρ κ rot) (speriodX_smul n H ρ κ rot hrot hκ) (e + 1)) :
    sfiberEquiv hd H ρ κ rot hrot hκ H' ρ' κ' rot' hrot' hκ' (g • c) =
      spiG H ρ κ H' ρ' κ' πH g • sfiberEquiv hd H ρ κ rot hrot hκ H' ρ' κ' rot' hrot' hκ' c := by
  apply Subtype.ext
  apply Subtype.ext
  show srestrict H ρ κ H' ρ' κ' (g • c.1.1) =
    spiG H ρ κ H' ρ' κ' πH g • srestrict H ρ κ H' ρ' κ' c.1.1
  conv_lhs => rw [← sextend_srestrict hd H ρ κ rot hrot hκ H' ρ' κ' c.1.1
    (isPeriodicPt_of_speriod n H ρ κ rot c.1.1 c.2), ← sextend_smul hd H ρ κ H' ρ' κ' πH hρπ hκπ]
  exact srestrict_sextend hd H ρ κ H' ρ' κ' _

include hρπ hκπ hπH in
/-- **The orbit counts agree** with the primitive stacks of length `e + 1`. -/
theorem card_orbits_sfiber_eq :
    Nat.card (Quotient (orbitRel ((stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K)
        (fiber (speriodX n H ρ κ rot) (speriodX_smul n H ρ κ rot hrot hκ) (e + 1)))) =
      Nat.card (Quotient (orbitRel ((stackSpec e H' ρ' κ').P × (stackSpec e H' ρ' κ').K)
        (fiber (speriodX e H' ρ' κ' rot') (speriodX_smul e H' ρ' κ' rot' hrot' hκ') (e + 1)))) :=
  card_orbits_eq_of_surjective (spiG H ρ κ H' ρ' κ' πH) (spiG_surjective H ρ κ H' ρ' κ' πH hπH)
    (sfiberEquiv hd H ρ κ rot hrot hκ H' ρ' κ' rot' hrot' hκ')
    (sfiberEquiv_smul hd H ρ κ rot hrot hκ H' ρ' κ' rot' hrot' hκ' πH hρπ hκπ)

end STransport

/-! ## Orbit types of the `D_k` options -/

lemma dihParity_dihRed {n e : ℕ} (hd : e + 1 ∣ n + 1) (h : DihedralGroup (n + 1)) :
    dihParity (e + 1) (dihRed hd h) = dihParity (n + 1) h := by
  rcases h with a | i <;> rfl

section Types

-- An option for every period: `κ n` on `D_{n+1}`, rotations never swap, and
-- compatible with reducing the period.
variable (κf : ∀ n, DihedralGroup (n + 1) →* Multiplicative (ZMod 2))
  (hκr : ∀ n, κf n (r 1) = 1)
  (hκred : ∀ {n e : ℕ} (hd : e + 1 ∣ n + 1) (h : DihedralGroup (n + 1)),
    κf e (dihRed hd h) = κf n h)

/-- Stacks of length `n + 1` and minimal period `d`. -/
noncomputable abbrev Fib (n d : ℕ) : SubMulAction
    ((stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (κf n)).P ×
      (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (κf n)).K)
    ((stackRows n (DihedralGroup (n + 1)) (MonoidHom.id _) (κf n)).chains (n + 1)) :=
  fiber (speriodX n _ (MonoidHom.id _) (κf n) (r 1)) (speriodX_smul n _ _ _ (r 1) rfl (hκr n)) d

/-- Primitive orbits of length `e + 1`. -/
noncomputable abbrev primCount (e : ℕ) : ℕ :=
  Nat.card (Quotient (orbitRel
    ((stackSpec e (DihedralGroup (e + 1)) (MonoidHom.id _) (κf e)).P ×
      (stackSpec e (DihedralGroup (e + 1)) (MonoidHom.id _) (κf e)).K) (Fib κf hκr e (e + 1))))

/-- Achiral primitive orbits of length `e + 1`. -/
noncomputable abbrev primAch (e : ℕ) : ℕ :=
  numAchiral (X := Fib κf hκr e (e + 1)) (rotSub e (κf e))
    (Subgroup.normal_of_index_eq_two (rotSub_index e (κf e)))

/-- Achiral orbits of length `n + 1`. -/
noncomputable abbrev totalAch (n : ℕ) : ℕ :=
  numAchiral (X := (stackRows n (DihedralGroup (n + 1)) (MonoidHom.id _) (κf n)).chains (n + 1))
    (rotSub n (κf n)) (Subgroup.normal_of_index_eq_two (rotSub_index n (κf n)))

include hκred in
/-- **Orbits of length `n + 1` and minimal period `e + 1` = primitive orbits of
length `e + 1`.** -/
theorem types_count {n e : ℕ} (hd : e + 1 ∣ n + 1) :
    Nat.card (Quotient (orbitRel
      ((stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (κf n)).P ×
        (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (κf n)).K) (Fib κf hκr n (e + 1)))) =
      primCount κf hκr e :=
  card_orbits_sfiber_eq hd _ (MonoidHom.id _) (κf n) (r 1) rfl (hκr n) _ (MonoidHom.id _) (κf e)
    (r 1) rfl (hκr e) (dihRed hd) (dihRed_surjective hd) (fun _ => rfl) (hκred hd)

include hκred in
/-- **Achiral orbits of length `n + 1` and minimal period `e + 1` = achiral
primitive orbits of length `e + 1`.** -/
theorem types_achiral {n e : ℕ} (hd : e + 1 ∣ n + 1) :
    numAchiral (X := Fib κf hκr n (e + 1)) (rotSub n (κf n))
        (Subgroup.normal_of_index_eq_two (rotSub_index n (κf n))) = primAch κf hκr e :=
  numAchiral_eq_of_map _ _ _ _
    (spiG _ (MonoidHom.id _) (κf n) _ (MonoidHom.id _) (κf e) (dihRed hd))
    (spiG_surjective _ _ _ _ _ _ _ (dihRed_surjective hd))
    (fun g => by
      show dihParity (n + 1) g.2 = 1 ↔ dihParity (e + 1) (dihRed hd g.2) = 1
      erw [dihParity_dihRed hd g.2])
    (sfiberEquiv hd _ (MonoidHom.id _) (κf n) (r 1) rfl (hκr n) _ (MonoidHom.id _) (κf e) (r 1) rfl
      (hκr e))
    (sfiberEquiv_smul hd _ (MonoidHom.id _) (κf n) (r 1) rfl (hκr n) _ (MonoidHom.id _) (κf e)
      (r 1) rfl (hκr e) (dihRed hd) (fun _ => rfl) (hκred hd))

include hκred in
/-- **All orbits: `T(k) = Σ_{p ∣ k} T_prim(p)`.** -/
theorem total_eq_sum_prim (n : ℕ) :
    optCount n (DihedralGroup (n + 1)) (MonoidHom.id _) (κf n) =
      ∑ d ∈ (n + 1).divisors, primCount κf hκr (d - 1) := by
  rw [optCount, card_orbits_eq_sum_speriod n _ (MonoidHom.id _) (κf n) (r 1) rfl (hκr n)]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := Nat.pos_of_mem_divisors hd; omega⟩
  rw [Nat.add_sub_cancel]
  exact types_count κf hκr hκred (Nat.dvd_of_mem_divisors hd)

include hκred in
/-- **Achiral orbits: `A(k) = Σ_{p ∣ k} a(p)`.** -/
theorem totalAch_eq_sum_prim (n : ℕ) :
    totalAch κf n = ∑ d ∈ (n + 1).divisors, primAch κf hκr (d - 1) := by
  rw [totalAch, numAchiral_eq_sum_fibers _ _ (speriodX n _ (MonoidHom.id _) (κf n) (r 1))
    (speriodX_smul n _ _ _ (r 1) rfl (hκr n)) _ fun c => speriod_mem_divisors n _ _ _ (r 1) rfl
      (hκr n) c.1]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := Nat.pos_of_mem_divisors hd; omega⟩
  rw [Nat.add_sub_cancel]
  exact types_achiral κf hκr hκred (Nat.dvd_of_mem_divisors hd)

include hκred in
/-- **Chiral orbits of length `n + 1` and minimal period `e + 1`**: the primitive
orbits of length `e + 1` minus the achiral ones. -/
theorem types_chiral {n e : ℕ} (hd : e + 1 ∣ n + 1) :
    numChiral (X := Fib κf hκr n (e + 1)) (rotSub n (κf n))
        (Subgroup.normal_of_index_eq_two (rotSub_index n (κf n))) =
      primCount κf hκr e - primAch κf hκr e := by
  have h := numAchiral_add_numChiral (X := Fib κf hκr n (e + 1)) (rotSub n (κf n))
    (rotSub_index n (κf n))
  rw [types_count κf hκr hκred hd, types_achiral κf hκr hκred hd] at h
  omega

end Types

/-! ## The non-polar and Hägg-type options -/

lemma one_dihRed {n e : ℕ} (hd : e + 1 ∣ n + 1) (h : DihedralGroup (n + 1)) :
    (1 : DihedralGroup (e + 1) →* Multiplicative (ZMod 2)) (dihRed hd h) =
      (1 : DihedralGroup (n + 1) →* Multiplicative (ZMod 2)) h := rfl

/-- **For odd `k`, there is no achiral primitive Hägg-type stack of length `k`.** -/
theorem primAch_haggs_odd (e : ℕ) (ho : Odd (e + 1)) :
    primAch (fun n => dihParity (n + 1)) (fun _ => rfl) e = 0 := by
  have h := totalAch_eq_sum_prim (fun n => dihParity (n + 1)) (fun _ => rfl)
    (fun hd h => dihParity_dihRed hd h) e
  have h0 : totalAch (fun n => dihParity (n + 1)) e = 0 := haggs_achiral_odd e ho
  rw [h0] at h
  have hmem : e + 1 ∈ (e + 1).divisors := Nat.mem_divisors_self _ (Nat.succ_ne_zero e)
  have := (Finset.sum_eq_zero_iff.1 h.symm) (e + 1) hmem
  simpa using this

/-- **For odd `k`, every Hägg-type stack of every period is chiral**: no orbit
of length `k` and minimal period `p ∣ k` is achiral. -/
theorem haggs_types_chiral_odd {n e : ℕ} (hd : e + 1 ∣ n + 1) (ho : Odd (n + 1)) :
    numAchiral (X := Fib (fun n => dihParity (n + 1)) (fun _ => rfl) n (e + 1))
        (rotSub n (dihParity (n + 1)))
        (Subgroup.normal_of_index_eq_two (rotSub_index n (dihParity (n + 1)))) = 0 := by
  rw [types_achiral (fun n => dihParity (n + 1)) (fun _ => rfl)
    (fun hd h => dihParity_dihRed hd h) hd]
  exact primAch_haggs_odd e (ho.of_dvd_nat hd)

/-! ## Möbius inversion and values -/

section Moebius

variable (κf : ∀ n, DihedralGroup (n + 1) →* Multiplicative (ZMod 2))
  (hκr : ∀ n, κf n (r 1) = 1)
  (hκred : ∀ {n e : ℕ} (hd : e + 1 ∣ n + 1) (h : DihedralGroup (n + 1)),
    κf e (dihRed hd h) = κf n h)

include hκred in
/-- **Achiral primitive orbits by Möbius inversion**: `a(k) = Σ_{ab = k} μ(a) A(b)`. -/
theorem primAch_moebius (k : ℕ) (hk : 0 < k) :
    (primAch κf hκr (k - 1) : ℤ) =
      ∑ x ∈ k.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) *
        (totalAch κf (x.2 - 1) : ℤ) := by
  refine ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (primAch κf hκr (d - 1) : ℤ))
    (g := fun k => (totalAch κf (k - 1) : ℤ))).1 (fun m hm => ?_) k hk).symm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, totalAch_eq_sum_prim κf hκr hκred, Nat.cast_sum]

include hκred in
/-- **Primitive orbits by Möbius inversion**: `T_prim(k) = Σ_{ab = k} μ(a) T(b)`. -/
theorem primCount_moebius (k : ℕ) (hk : 0 < k) :
    (primCount κf hκr (k - 1) : ℤ) =
      ∑ x ∈ k.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) *
        (optCount (x.2 - 1) (DihedralGroup (x.2 - 1 + 1)) (MonoidHom.id _) (κf (x.2 - 1)) : ℤ) := by
  refine ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (primCount κf hκr (d - 1) : ℤ))
    (g := fun k => (optCount (k - 1) (DihedralGroup (k - 1 + 1)) (MonoidHom.id _) (κf (k - 1)) : ℤ))).1
    (fun m hm => ?_) k hk).symm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, total_eq_sum_prim κf hκr hκred, Nat.cast_sum]

end Moebius

/-- The non-polar option for every period. -/
abbrev κF : ∀ n, DihedralGroup (n + 1) →* Multiplicative (ZMod 2) := fun _ => 1
/-- The Hägg-type option for every period. -/
abbrev κX : ∀ n, DihedralGroup (n + 1) →* Multiplicative (ZMod 2) := fun n => dihParity (n + 1)

/-- Primitive non-polar orbits of length `e + 1`. -/
noncomputable abbrev primF (e : ℕ) : ℕ := primCount κF (fun _ => rfl) e
/-- Achiral primitive non-polar orbits of length `e + 1`. -/
noncomputable abbrev primFA (e : ℕ) : ℕ := primAch κF (fun _ => rfl) e
/-- Primitive Hägg-type orbits of length `e + 1`. -/
noncomputable abbrev primX (e : ℕ) : ℕ := primCount κX (fun _ => rfl) e
/-- Achiral primitive Hägg-type orbits of length `e + 1`. -/
noncomputable abbrev primXA (e : ℕ) : ℕ := primAch κX (fun _ => rfl) e

lemma flips_eq_sum_primF (n : ℕ) : flips n = ∑ d ∈ (n + 1).divisors, primF (d - 1) :=
  total_eq_sum_prim κF (fun _ => rfl) (fun _ _ => rfl) n
lemma achF_eq_sum_primFA (n : ℕ) : totalAch κF n = ∑ d ∈ (n + 1).divisors, primFA (d - 1) :=
  totalAch_eq_sum_prim κF (fun _ => rfl) (fun _ _ => rfl) n
lemma haggs_eq_sum_primX (n : ℕ) : haggs n = ∑ d ∈ (n + 1).divisors, primX (d - 1) :=
  total_eq_sum_prim κX (fun _ => rfl) (fun hd h => dihParity_dihRed hd h) n
lemma achX_eq_sum_primXA (n : ℕ) : totalAch κX n = ∑ d ∈ (n + 1).divisors, primXA (d - 1) :=
  totalAch_eq_sum_prim κX (fun _ => rfl) (fun hd h => dihParity_dihRed hd h) n

/-! Values for `k = 1, …, 8`, checked against a direct enumeration of the
orbits by period and chirality. The proofs are generated uniformly, so some
`simp` arguments go unused. -/

section Values

set_option linter.unusedSimpArgs false

theorem tF_val_1 : flips 0 = 2 := by
  have h : flips 0 * (2 * (0 + 1)) = 4 := (flips_closed 0).trans (by decide)
  omega

theorem tF_val_2 : flips 1 = 3 := by
  have h : flips 1 * (2 * (1 + 1)) = 12 := (flips_closed 1).trans (by decide)
  omega

theorem tF_val_3 : flips 2 = 4 := by
  have h : flips 2 * (2 * (2 + 1)) = 24 := (flips_closed 2).trans (by decide)
  omega

theorem tF_val_4 : flips 3 = 6 := by
  have h : flips 3 * (2 * (3 + 1)) = 48 := (flips_closed 3).trans (by decide)
  omega

theorem tF_val_5 : flips 4 = 8 := by
  have h : flips 4 * (2 * (4 + 1)) = 80 := (flips_closed 4).trans (by decide)
  omega

theorem tF_val_6 : flips 5 = 13 := by
  have h : flips 5 * (2 * (5 + 1)) = 156 := (flips_closed 5).trans (by decide)
  omega

theorem tF_val_7 : flips 6 = 18 := by
  have h : flips 6 * (2 * (6 + 1)) = 252 := (flips_closed 6).trans (by decide)
  omega

theorem tF_val_8 : flips 7 = 30 := by
  have h : flips 7 * (2 * (7 + 1)) = 480 := (flips_closed 7).trans (by decide)
  omega

theorem aF_val_1 : totalAch κF 0 = 2 := by
  have h : (0 + 1) * totalAch κF 0 = 2 := (flips_achiral 0).trans (by decide)
  omega

theorem aF_val_2 : totalAch κF 1 = 3 := by
  have h : (1 + 1) * totalAch κF 1 = 6 := (flips_achiral 1).trans (by decide)
  omega

theorem aF_val_3 : totalAch κF 2 = 4 := by
  have h : (2 + 1) * totalAch κF 2 = 12 := (flips_achiral 2).trans (by decide)
  omega

theorem aF_val_4 : totalAch κF 3 = 6 := by
  have h : (3 + 1) * totalAch κF 3 = 24 := (flips_achiral 3).trans (by decide)
  omega

theorem aF_val_5 : totalAch κF 4 = 8 := by
  have h : (4 + 1) * totalAch κF 4 = 40 := (flips_achiral 4).trans (by decide)
  omega

theorem aF_val_6 : totalAch κF 5 = 12 := by
  have h : (5 + 1) * totalAch κF 5 = 72 := (flips_achiral 5).trans (by decide)
  omega

theorem aF_val_7 : totalAch κF 6 = 16 := by
  have h : (6 + 1) * totalAch κF 6 = 112 := (flips_achiral 6).trans (by decide)
  omega

theorem aF_val_8 : totalAch κF 7 = 24 := by
  have h : (7 + 1) * totalAch κF 7 = 192 := (flips_achiral 7).trans (by decide)
  omega

theorem tX_val_1 : haggs 0 = 1 := by
  have h : haggs 0 * (2 * (0 + 1)) = 2 := (haggs_closed 0).trans (by decide)
  omega

theorem tX_val_2 : haggs 1 = 2 := by
  have h : haggs 1 * (2 * (1 + 1)) = 8 := (haggs_closed 1).trans (by decide)
  omega

theorem tX_val_3 : haggs 2 = 2 := by
  have h : haggs 2 * (2 * (2 + 1)) = 12 := (haggs_closed 2).trans (by decide)
  omega

theorem tX_val_4 : haggs 3 = 4 := by
  have h : haggs 3 * (2 * (3 + 1)) = 32 := (haggs_closed 3).trans (by decide)
  omega

theorem tX_val_5 : haggs 4 = 4 := by
  have h : haggs 4 * (2 * (4 + 1)) = 40 := (haggs_closed 4).trans (by decide)
  omega

theorem tX_val_6 : haggs 5 = 9 := by
  have h : haggs 5 * (2 * (5 + 1)) = 108 := (haggs_closed 5).trans (by decide)
  omega

theorem tX_val_7 : haggs 6 = 10 := by
  have h : haggs 6 * (2 * (6 + 1)) = 140 := (haggs_closed 6).trans (by decide)
  omega

theorem tX_val_8 : haggs 7 = 22 := by
  have h : haggs 7 * (2 * (7 + 1)) = 352 := (haggs_closed 7).trans (by decide)
  omega

theorem aX_val_1 : totalAch κX 0 = 0 := by
  have h : (0 + 1) * totalAch κX 0 = 0 := (haggs_achiral 0).trans (by decide)
  omega

theorem aX_val_2 : totalAch κX 1 = 1 := by
  have h : (1 + 1) * totalAch κX 1 = 2 := (haggs_achiral 1).trans (by decide)
  omega

theorem aX_val_3 : totalAch κX 2 = 0 := by
  have h : (2 + 1) * totalAch κX 2 = 0 := (haggs_achiral 2).trans (by decide)
  omega

theorem aX_val_4 : totalAch κX 3 = 2 := by
  have h : (3 + 1) * totalAch κX 3 = 8 := (haggs_achiral 3).trans (by decide)
  omega

theorem aX_val_5 : totalAch κX 4 = 0 := by
  have h : (4 + 1) * totalAch κX 4 = 0 := (haggs_achiral 4).trans (by decide)
  omega

theorem aX_val_6 : totalAch κX 5 = 4 := by
  have h : (5 + 1) * totalAch κX 5 = 24 := (haggs_achiral 5).trans (by decide)
  omega

theorem aX_val_7 : totalAch κX 6 = 0 := by
  have h : (6 + 1) * totalAch κX 6 = 0 := (haggs_achiral 6).trans (by decide)
  omega

theorem aX_val_8 : totalAch κX 7 = 8 := by
  have h : (7 + 1) * totalAch κX 7 = 64 := (haggs_achiral 7).trans (by decide)
  omega

theorem primF_val_1 : primF 0 = 2 := by
  have h := flips_eq_sum_primF 0
  rw [tF_val_1, show Nat.divisors (0 + 1) = ({1} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  omega

theorem primF_val_2 : primF 1 = 1 := by
  have h := flips_eq_sum_primF 1
  rw [tF_val_2, show Nat.divisors (1 + 1) = ({1, 2} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primF_val_1] at h
  omega

theorem primF_val_3 : primF 2 = 2 := by
  have h := flips_eq_sum_primF 2
  rw [tF_val_3, show Nat.divisors (2 + 1) = ({1, 3} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primF_val_1] at h
  omega

theorem primF_val_4 : primF 3 = 3 := by
  have h := flips_eq_sum_primF 3
  rw [tF_val_4, show Nat.divisors (3 + 1) = ({1, 2, 4} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primF_val_1, primF_val_2] at h
  omega

theorem primF_val_5 : primF 4 = 6 := by
  have h := flips_eq_sum_primF 4
  rw [tF_val_5, show Nat.divisors (4 + 1) = ({1, 5} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primF_val_1] at h
  omega

theorem primF_val_6 : primF 5 = 8 := by
  have h := flips_eq_sum_primF 5
  rw [tF_val_6, show Nat.divisors (5 + 1) = ({1, 2, 3, 6} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primF_val_1, primF_val_2, primF_val_3] at h
  omega

theorem primF_val_7 : primF 6 = 16 := by
  have h := flips_eq_sum_primF 6
  rw [tF_val_7, show Nat.divisors (6 + 1) = ({1, 7} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primF_val_1] at h
  omega

theorem primF_val_8 : primF 7 = 24 := by
  have h := flips_eq_sum_primF 7
  rw [tF_val_8, show Nat.divisors (7 + 1) = ({1, 2, 4, 8} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primF_val_1, primF_val_2, primF_val_4] at h
  omega

theorem primFA_val_1 : primFA 0 = 2 := by
  have h := achF_eq_sum_primFA 0
  rw [aF_val_1, show Nat.divisors (0 + 1) = ({1} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  omega

theorem primFA_val_2 : primFA 1 = 1 := by
  have h := achF_eq_sum_primFA 1
  rw [aF_val_2, show Nat.divisors (1 + 1) = ({1, 2} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primFA_val_1] at h
  omega

theorem primFA_val_3 : primFA 2 = 2 := by
  have h := achF_eq_sum_primFA 2
  rw [aF_val_3, show Nat.divisors (2 + 1) = ({1, 3} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primFA_val_1] at h
  omega

theorem primFA_val_4 : primFA 3 = 3 := by
  have h := achF_eq_sum_primFA 3
  rw [aF_val_4, show Nat.divisors (3 + 1) = ({1, 2, 4} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primFA_val_1, primFA_val_2] at h
  omega

theorem primFA_val_5 : primFA 4 = 6 := by
  have h := achF_eq_sum_primFA 4
  rw [aF_val_5, show Nat.divisors (4 + 1) = ({1, 5} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primFA_val_1] at h
  omega

theorem primFA_val_6 : primFA 5 = 7 := by
  have h := achF_eq_sum_primFA 5
  rw [aF_val_6, show Nat.divisors (5 + 1) = ({1, 2, 3, 6} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primFA_val_1, primFA_val_2, primFA_val_3] at h
  omega

theorem primFA_val_7 : primFA 6 = 14 := by
  have h := achF_eq_sum_primFA 6
  rw [aF_val_7, show Nat.divisors (6 + 1) = ({1, 7} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primFA_val_1] at h
  omega

theorem primFA_val_8 : primFA 7 = 18 := by
  have h := achF_eq_sum_primFA 7
  rw [aF_val_8, show Nat.divisors (7 + 1) = ({1, 2, 4, 8} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primFA_val_1, primFA_val_2, primFA_val_4] at h
  omega

theorem primX_val_1 : primX 0 = 1 := by
  have h := haggs_eq_sum_primX 0
  rw [tX_val_1, show Nat.divisors (0 + 1) = ({1} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  omega

theorem primX_val_2 : primX 1 = 1 := by
  have h := haggs_eq_sum_primX 1
  rw [tX_val_2, show Nat.divisors (1 + 1) = ({1, 2} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primX_val_1] at h
  omega

theorem primX_val_3 : primX 2 = 1 := by
  have h := haggs_eq_sum_primX 2
  rw [tX_val_3, show Nat.divisors (2 + 1) = ({1, 3} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primX_val_1] at h
  omega

theorem primX_val_4 : primX 3 = 2 := by
  have h := haggs_eq_sum_primX 3
  rw [tX_val_4, show Nat.divisors (3 + 1) = ({1, 2, 4} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primX_val_1, primX_val_2] at h
  omega

theorem primX_val_5 : primX 4 = 3 := by
  have h := haggs_eq_sum_primX 4
  rw [tX_val_5, show Nat.divisors (4 + 1) = ({1, 5} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primX_val_1] at h
  omega

theorem primX_val_6 : primX 5 = 6 := by
  have h := haggs_eq_sum_primX 5
  rw [tX_val_6, show Nat.divisors (5 + 1) = ({1, 2, 3, 6} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primX_val_1, primX_val_2, primX_val_3] at h
  omega

theorem primX_val_7 : primX 6 = 9 := by
  have h := haggs_eq_sum_primX 6
  rw [tX_val_7, show Nat.divisors (6 + 1) = ({1, 7} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primX_val_1] at h
  omega

theorem primX_val_8 : primX 7 = 18 := by
  have h := haggs_eq_sum_primX 7
  rw [tX_val_8, show Nat.divisors (7 + 1) = ({1, 2, 4, 8} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primX_val_1, primX_val_2, primX_val_4] at h
  omega

theorem primXA_val_1 : primXA 0 = 0 := by
  have h := achX_eq_sum_primXA 0
  rw [aX_val_1, show Nat.divisors (0 + 1) = ({1} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  omega

theorem primXA_val_2 : primXA 1 = 1 := by
  have h := achX_eq_sum_primXA 1
  rw [aX_val_2, show Nat.divisors (1 + 1) = ({1, 2} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primXA_val_1] at h
  omega

theorem primXA_val_3 : primXA 2 = 0 := by
  have h := achX_eq_sum_primXA 2
  rw [aX_val_3, show Nat.divisors (2 + 1) = ({1, 3} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primXA_val_1] at h
  omega

theorem primXA_val_4 : primXA 3 = 1 := by
  have h := achX_eq_sum_primXA 3
  rw [aX_val_4, show Nat.divisors (3 + 1) = ({1, 2, 4} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primXA_val_1, primXA_val_2] at h
  omega

theorem primXA_val_5 : primXA 4 = 0 := by
  have h := achX_eq_sum_primXA 4
  rw [aX_val_5, show Nat.divisors (4 + 1) = ({1, 5} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primXA_val_1] at h
  omega

theorem primXA_val_6 : primXA 5 = 3 := by
  have h := achX_eq_sum_primXA 5
  rw [aX_val_6, show Nat.divisors (5 + 1) = ({1, 2, 3, 6} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primXA_val_1, primXA_val_2, primXA_val_3] at h
  omega

theorem primXA_val_7 : primXA 6 = 0 := by
  have h := achX_eq_sum_primXA 6
  rw [aX_val_7, show Nat.divisors (6 + 1) = ({1, 7} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primXA_val_1] at h
  omega

theorem primXA_val_8 : primXA 7 = 6 := by
  have h := achX_eq_sum_primXA 7
  rw [aX_val_8, show Nat.divisors (7 + 1) = ({1, 2, 4, 8} : Finset ℕ) from by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  simp only [primXA_val_1, primXA_val_2, primXA_val_4] at h
  omega

end Values

/-- info: 'Strata.Test.Necklaces.haggs_types_chiral_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms haggs_types_chiral_odd

end Strata.Test.Necklaces
