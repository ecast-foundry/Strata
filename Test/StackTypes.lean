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

variable (n : ℕ) (Γ : Type) [Group Γ] (ρ : Γ →* DihedralGroup (n + 1))
  (χ : Γ →* Multiplicative (ZMod 2))

/-- The word of a stack: its choice at each position of the period. -/
def sword (c : (stackSpec n Γ ρ χ).Chain (n + 1)) : ZMod (n + 1) → Bool :=
  fun x => c.rows x (site1 n Γ ρ χ)

lemma sword_injective : Injective (sword n Γ ρ χ) := fun c d h =>
  ColumnarSpec.Chain.ext fun i j => by
    rw [eq_site1 n Γ ρ χ j]
    exact congrFun h i

/-- The action on words: permute the positions, then swap according to `χ`. -/
lemma sword_smul (g : (stackSpec n Γ ρ χ).G)
    (c : (stackSpec n Γ ρ χ).Chain (n + 1)) (x : ZMod (n + 1)) :
    sword n Γ ρ χ (g • c) x =
      involutionHom (Equiv.swap false true) (Equiv.swap_mul_self false true) (χ g)
        (sword n Γ ρ χ c (((stackSpec n Γ ρ χ).layerAct (n + 1) g)⁻¹ x)) := by
  unfold sword
  show (stackSpec n Γ ρ χ).tokenAct g (c.rows _
    (((stackSpec n Γ ρ χ).siteAct g)⁻¹ (site1 n Γ ρ χ))) = _
  rw [eq_site1 n Γ ρ χ (((stackSpec n Γ ρ χ).siteAct g)⁻¹ (site1 n Γ ρ χ))]
  rfl

lemma slayerAct_inv_apply (t : (stackSpec n Γ ρ χ).G) (x : ZMod (n + 1)) :
    ((stackSpec n Γ ρ χ).layerAct (n + 1) t)⁻¹ x = (dihPerm (n + 1) (ρ t))⁻¹ x := by
  rw [← stack_layerAct]
  rfl

variable (rot : Γ) (hrot : ρ rot = r 1) (hχ : χ rot = 1)

/-- The one-step rotation, as an element of the group. -/
def srotElt : (stackSpec n Γ ρ χ).G := rot

include hrot hχ in
/-- **`m` rotation steps shift the word by `m`.** -/
lemma sword_rot_iterate (m : ℕ) (c : (stackSpec n Γ ρ χ).Chain (n + 1)) (x : ZMod (n + 1)) :
    sword n Γ ρ χ ((srotElt n Γ ρ χ rot • ·)^[m] c) x = sword n Γ ρ χ c (x - m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', sword_smul, slayerAct_inv_apply, ih,
      show srotElt n Γ ρ χ rot = rot from rfl, hχ, involutionHom_one, Equiv.Perm.one_apply,
      hrot]
    congr 1
    simp [dihPerm, Equiv.Perm.inv_def]
    ring

/-- The minimal period of a stack under the one-step rotation. -/
noncomputable def speriod (c : (stackSpec n Γ ρ χ).Chain (n + 1)) : ℕ :=
  minimalPeriod (srotElt n Γ ρ χ rot • ·) c

include hrot hχ in
lemma isPeriodicPt_srot_iff (m : ℕ) (c : (stackSpec n Γ ρ χ).Chain (n + 1)) :
    IsPeriodicPt (srotElt n Γ ρ χ rot • ·) m c ↔
      ∀ x, sword n Γ ρ χ c (x + m) = sword n Γ ρ χ c x := by
  constructor
  · intro h x
    have := congrFun (congrArg (sword n Γ ρ χ) h) (x + m)
    rw [sword_rot_iterate n Γ ρ χ rot hrot hχ, add_sub_cancel_right] at this
    exact this.symm
  · intro h
    apply sword_injective n Γ ρ χ
    funext x
    rw [sword_rot_iterate n Γ ρ χ rot hrot hχ, ← h (x - m), sub_add_cancel]

include hrot hχ in
/-- **The minimal period is invariant under the whole group.** -/
lemma speriod_smul (g : (stackSpec n Γ ρ χ).G)
    (c : (stackSpec n Γ ρ χ).Chain (n + 1)) :
    speriod n Γ ρ χ rot (g • c) = speriod n Γ ρ χ rot c := by
  unfold speriod
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro m
  rw [isPeriodicPt_srot_iff n Γ ρ χ rot hrot hχ, isPeriodicPt_srot_iff n Γ ρ χ rot hrot hχ]
  simp only [sword_smul, slayerAct_inv_apply, EmbeddingLike.apply_eq_iff_eq]
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ : (∃ i, ρ g = r i) ∨ ∃ i, ρ g = sr i := by
    rcases ρ g with i | i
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

include hrot hχ in
lemma speriod_dvd (c : (stackSpec n Γ ρ χ).Chain (n + 1)) : speriod n Γ ρ χ rot c ∣ n + 1 := by
  apply IsPeriodicPt.minimalPeriod_dvd
  rw [isPeriodicPt_srot_iff n Γ ρ χ rot hrot hχ]
  intro x
  rw [show ((n + 1 : ℕ) : ZMod (n + 1)) = 0 from ZMod.natCast_self _, add_zero]

include hrot hχ in
lemma speriod_mem_divisors (c : (stackSpec n Γ ρ χ).Chain (n + 1)) :
    speriod n Γ ρ χ rot c ∈ (n + 1).divisors :=
  Nat.mem_divisors.2 ⟨speriod_dvd n Γ ρ χ rot hrot hχ c, Nat.succ_ne_zero n⟩

lemma isPeriodicPt_of_speriod {e : ℕ} (c : (stackSpec n Γ ρ χ).Chain (n + 1))
    (hc : speriod n Γ ρ χ rot c = e + 1) : IsPeriodicPt (srotElt n Γ ρ χ rot • ·) (e + 1) c :=
  hc ▸ isPeriodicPt_minimalPeriod _ _

/-- The minimal period on the valid stacks (all stacks). -/
noncomputable def speriodX : (stackRows n Γ ρ χ).chains (n + 1) → ℕ :=
  fun c => speriod n Γ ρ χ rot c.1

include hrot hχ in
lemma speriodX_smul (g : (stackSpec n Γ ρ χ).G)
    (c : (stackRows n Γ ρ χ).chains (n + 1)) :
    speriodX n Γ ρ χ rot (g • c) = speriodX n Γ ρ χ rot c :=
  speriod_smul n Γ ρ χ rot hrot hχ g c.1

include hrot hχ in
/-- **The orbits split by minimal period.** -/
theorem card_orbits_eq_sum_speriod :
    Nat.card (Quotient (orbitRel ((stackSpec n Γ ρ χ).G)
        ((stackRows n Γ ρ χ).chains (n + 1)))) =
      ∑ d ∈ (n + 1).divisors, Nat.card (Quotient (orbitRel
        ((stackSpec n Γ ρ χ).G)
        (fiber (speriodX n Γ ρ χ rot) (speriodX_smul n Γ ρ χ rot hrot hχ) d))) :=
  card_orbits_eq_sum_fibers _ _ _ fun c => speriod_mem_divisors n Γ ρ χ rot hrot hχ c.1

end SOneLength

/-! ## Repetition -/

section STransport

variable {n e : ℕ} (hd : e + 1 ∣ n + 1)
  (Γ : Type) [Group Γ] (ρ : Γ →* DihedralGroup (n + 1)) (χ : Γ →* Multiplicative (ZMod 2))
  (rot : Γ) (hrot : ρ rot = r 1) (hχ : χ rot = 1)
  (H' : Type) [Group H'] (ρ' : H' →* DihedralGroup (e + 1)) (χ' : H' →* Multiplicative (ZMod 2))
  (rot' : H') (hrot' : ρ' rot' = r 1) (hχ' : χ' rot' = 1)
  (πH : Γ →* H') (hπH : Surjective πH) (hρπ : ∀ h, ρ' (πH h) = dihRed hd (ρ h))
  (hχπ : ∀ h, χ' (πH h) = χ h)

/-- The group of period `n + 1` maps onto the group of period `e + 1`. -/
def spiG : (stackSpec n Γ ρ χ).G →*
    (stackSpec e H' ρ' χ').G :=
  πH

include hπH in
lemma spiG_surjective : Surjective (spiG Γ ρ χ H' ρ' χ' πH) := by
  intro h'
  obtain ⟨h, rfl⟩ := hπH h'
  exact ⟨h, rfl⟩

/-- Repeat a stack of length `e + 1` to length `n + 1`. -/
def sextend (u : (stackSpec e H' ρ' χ').Chain (e + 1)) : (stackSpec n Γ ρ χ).Chain (n + 1) :=
  ColumnarSpec.Chain.mk fun x _ => u.rows (red hd x) (site1 e H' ρ' χ')

/-- The first `e + 1` layers of a stack of length `n + 1`. -/
def srestrict (c : (stackSpec n Γ ρ χ).Chain (n + 1)) : (stackSpec e H' ρ' χ').Chain (e + 1) :=
  ColumnarSpec.Chain.mk fun y _ =>
    c.rows ((@ZMod.val (e + 1) y : ℕ) : ZMod (n + 1)) (site1 n Γ ρ χ)

lemma sword_sextend (u : (stackSpec e H' ρ' χ').Chain (e + 1)) (x : ZMod (n + 1)) :
    sword n Γ ρ χ (sextend hd Γ ρ χ H' ρ' χ' u) x = sword e H' ρ' χ' u (red hd x) := rfl

lemma sword_srestrict (c : (stackSpec n Γ ρ χ).Chain (n + 1)) (y : ZMod (e + 1)) :
    sword e H' ρ' χ' (srestrict Γ ρ χ H' ρ' χ' c) y =
      sword n Γ ρ χ c ((ZMod.val y : ℕ) : ZMod (n + 1)) :=
  rfl

lemma srestrict_sextend (u : (stackSpec e H' ρ' χ').Chain (e + 1)) :
    srestrict Γ ρ χ H' ρ' χ' (sextend hd Γ ρ χ H' ρ' χ' u) = u := by
  apply sword_injective e H' ρ' χ'
  funext y
  rw [sword_srestrict, sword_sextend, map_natCast, ZMod.natCast_zmod_val]

include hrot hχ in
lemma sextend_srestrict (c : (stackSpec n Γ ρ χ).Chain (n + 1))
    (hc : IsPeriodicPt (srotElt n Γ ρ χ rot • ·) (e + 1) c) :
    sextend hd Γ ρ χ H' ρ' χ' (srestrict Γ ρ χ H' ρ' χ' c) = c := by
  rw [isPeriodicPt_srot_iff n Γ ρ χ rot hrot hχ] at hc
  have hq : ∀ (q : ℕ) (y : ZMod (n + 1)),
      sword n Γ ρ χ c (y + (q * (e + 1) : ℕ)) = sword n Γ ρ χ c y := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro y
      rw [show ((q + 1) * (e + 1) : ℕ) = q * (e + 1) + (e + 1) by ring, Nat.cast_add, ← add_assoc,
        hc, ih]
  apply sword_injective n Γ ρ χ
  funext x
  rw [sword_sextend, sword_srestrict, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Nat.mod_add_div (ZMod.val x) (e + 1), mul_comm,
    Nat.cast_add]
  exact (hq _ _).symm

include hrot hχ hrot' hχ' in
lemma speriod_sextend (u : (stackSpec e H' ρ' χ').Chain (e + 1)) :
    speriod n Γ ρ χ rot (sextend hd Γ ρ χ H' ρ' χ' u) = speriod e H' ρ' χ' rot' u := by
  unfold speriod
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro m
  rw [isPeriodicPt_srot_iff n Γ ρ χ rot hrot hχ, isPeriodicPt_srot_iff e H' ρ' χ' rot' hrot' hχ']
  simp only [sword_sextend, map_add, map_natCast]
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := ZMod.castHom_surjective hd y
    exact h x
  · intro h x
    exact h _

include hρπ hχπ in
lemma sextend_smul (g : (stackSpec n Γ ρ χ).G)
    (u : (stackSpec e H' ρ' χ').Chain (e + 1)) :
    sextend hd Γ ρ χ H' ρ' χ' (spiG Γ ρ χ H' ρ' χ' πH g • u) = g • sextend hd Γ ρ χ H' ρ' χ' u := by
  apply sword_injective n Γ ρ χ
  funext x
  rw [sword_sextend, sword_smul, sword_smul, slayerAct_inv_apply, slayerAct_inv_apply,
    sword_sextend, show spiG Γ ρ χ H' ρ' χ' πH g = πH g from rfl]
  erw [hχπ g, hρπ g, red_dihPerm_inv]

include hd hrot hχ hrot' hχ' in
lemma speriod_srestrict (c : (stackSpec n Γ ρ χ).Chain (n + 1))
    (hc : speriod n Γ ρ χ rot c = e + 1) :
    speriod e H' ρ' χ' rot' (srestrict Γ ρ χ H' ρ' χ' c) = e + 1 := by
  rw [← speriod_sextend hd Γ ρ χ rot hrot hχ H' ρ' χ' rot' hrot' hχ',
    sextend_srestrict hd Γ ρ χ rot hrot hχ H' ρ' χ' c (isPeriodicPt_of_speriod n Γ ρ χ rot c hc), hc]

include hd in
/-- **Stacks of length `n + 1` and minimal period `e + 1` are the primitive
stacks of length `e + 1`.** -/
def sfiberEquiv :
    fiber (speriodX n Γ ρ χ rot) (speriodX_smul n Γ ρ χ rot hrot hχ) (e + 1) ≃
      fiber (speriodX e H' ρ' χ' rot') (speriodX_smul e H' ρ' χ' rot' hrot' hχ') (e + 1) where
  toFun c := ⟨⟨srestrict Γ ρ χ H' ρ' χ' c.1.1, fun _ => trivial⟩,
    speriod_srestrict hd Γ ρ χ rot hrot hχ H' ρ' χ' rot' hrot' hχ' c.1.1 c.2⟩
  invFun u := ⟨⟨sextend hd Γ ρ χ H' ρ' χ' u.1.1, fun _ => trivial⟩,
    (speriod_sextend hd Γ ρ χ rot hrot hχ H' ρ' χ' rot' hrot' hχ' u.1.1).trans u.2⟩
  left_inv c := Subtype.ext (Subtype.ext (sextend_srestrict hd Γ ρ χ rot hrot hχ H' ρ' χ' c.1.1
    (isPeriodicPt_of_speriod n Γ ρ χ rot c.1.1 c.2)))
  right_inv u := Subtype.ext (Subtype.ext (srestrict_sextend hd Γ ρ χ H' ρ' χ' u.1.1))

include hρπ hχπ in
lemma sfiberEquiv_smul (g : (stackSpec n Γ ρ χ).G)
    (c : fiber (speriodX n Γ ρ χ rot) (speriodX_smul n Γ ρ χ rot hrot hχ) (e + 1)) :
    sfiberEquiv hd Γ ρ χ rot hrot hχ H' ρ' χ' rot' hrot' hχ' (g • c) =
      spiG Γ ρ χ H' ρ' χ' πH g • sfiberEquiv hd Γ ρ χ rot hrot hχ H' ρ' χ' rot' hrot' hχ' c := by
  apply Subtype.ext
  apply Subtype.ext
  show srestrict Γ ρ χ H' ρ' χ' (g • c.1.1) =
    spiG Γ ρ χ H' ρ' χ' πH g • srestrict Γ ρ χ H' ρ' χ' c.1.1
  conv_lhs => rw [← sextend_srestrict hd Γ ρ χ rot hrot hχ H' ρ' χ' c.1.1
    (isPeriodicPt_of_speriod n Γ ρ χ rot c.1.1 c.2), ← sextend_smul hd Γ ρ χ H' ρ' χ' πH hρπ hχπ]
  exact srestrict_sextend hd Γ ρ χ H' ρ' χ' _

include hρπ hχπ hπH in
/-- **The orbit counts agree** with the primitive stacks of length `e + 1`. -/
theorem card_orbits_sfiber_eq :
    Nat.card (Quotient (orbitRel ((stackSpec n Γ ρ χ).G)
        (fiber (speriodX n Γ ρ χ rot) (speriodX_smul n Γ ρ χ rot hrot hχ) (e + 1)))) =
      Nat.card (Quotient (orbitRel ((stackSpec e H' ρ' χ').G)
        (fiber (speriodX e H' ρ' χ' rot') (speriodX_smul e H' ρ' χ' rot' hrot' hχ') (e + 1)))) :=
  card_orbits_eq_of_surjective (spiG Γ ρ χ H' ρ' χ' πH) (spiG_surjective Γ ρ χ H' ρ' χ' πH hπH)
    (sfiberEquiv hd Γ ρ χ rot hrot hχ H' ρ' χ' rot' hrot' hχ')
    (sfiberEquiv_smul hd Γ ρ χ rot hrot hχ H' ρ' χ' rot' hrot' hχ' πH hρπ hχπ)

end STransport

/-! ## Orbit types of the `D_k` options -/

lemma dihParity_dihRed {n e : ℕ} (hd : e + 1 ∣ n + 1) (h : DihedralGroup (n + 1)) :
    dihParity (e + 1) (dihRed hd h) = dihParity (n + 1) h := by
  rcases h with a | i <;> rfl

section Types

-- An option for every period: `χ n` on `D_{n+1}`, rotations never swap, and
-- compatible with reducing the period.
variable (χf : ∀ n, DihedralGroup (n + 1) →* Multiplicative (ZMod 2))
  (hχr : ∀ n, χf n (r 1) = 1)
  (hχred : ∀ {n e : ℕ} (hd : e + 1 ∣ n + 1) (h : DihedralGroup (n + 1)),
    χf e (dihRed hd h) = χf n h)

/-- Stacks of length `n + 1` and minimal period `d`. -/
noncomputable abbrev Fib (n d : ℕ) : SubMulAction
    ((stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (χf n)).G)
    ((stackRows n (DihedralGroup (n + 1)) (MonoidHom.id _) (χf n)).chains (n + 1)) :=
  fiber (speriodX n _ (MonoidHom.id _) (χf n) (r 1)) (speriodX_smul n _ _ _ (r 1) rfl (hχr n)) d

/-- Primitive orbits of length `e + 1`. -/
noncomputable abbrev primCount (e : ℕ) : ℕ :=
  Nat.card (Quotient (orbitRel
    ((stackSpec e (DihedralGroup (e + 1)) (MonoidHom.id _) (χf e)).G) (Fib χf hχr e (e + 1))))

/-- Achiral primitive orbits of length `e + 1`. -/
noncomputable abbrev primAch (e : ℕ) : ℕ :=
  numAchiral (X := Fib χf hχr e (e + 1)) (rotSub e (χf e))
    (Subgroup.normal_of_index_eq_two (rotSub_index e (χf e)))

/-- Achiral orbits of length `n + 1`. -/
noncomputable abbrev totalAch (n : ℕ) : ℕ :=
  numAchiral (X := (stackRows n (DihedralGroup (n + 1)) (MonoidHom.id _) (χf n)).chains (n + 1))
    (rotSub n (χf n)) (Subgroup.normal_of_index_eq_two (rotSub_index n (χf n)))

include hχred in
/-- **Orbits of length `n + 1` and minimal period `e + 1` = primitive orbits of
length `e + 1`.** -/
theorem types_count {n e : ℕ} (hd : e + 1 ∣ n + 1) :
    Nat.card (Quotient (orbitRel
      ((stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (χf n)).G) (Fib χf hχr n (e + 1)))) =
      primCount χf hχr e :=
  card_orbits_sfiber_eq hd _ (MonoidHom.id _) (χf n) (r 1) rfl (hχr n) _ (MonoidHom.id _) (χf e)
    (r 1) rfl (hχr e) (dihRed hd) (dihRed_surjective hd) (fun _ => rfl) (hχred hd)

include hχred in
/-- **Achiral orbits of length `n + 1` and minimal period `e + 1` = achiral
primitive orbits of length `e + 1`.** -/
theorem types_achiral {n e : ℕ} (hd : e + 1 ∣ n + 1) :
    numAchiral (X := Fib χf hχr n (e + 1)) (rotSub n (χf n))
        (Subgroup.normal_of_index_eq_two (rotSub_index n (χf n))) = primAch χf hχr e :=
  numAchiral_eq_of_map _ _ _ _
    (spiG _ (MonoidHom.id _) (χf n) _ (MonoidHom.id _) (χf e) (dihRed hd))
    (spiG_surjective _ _ _ _ _ _ _ (dihRed_surjective hd))
    (fun g => by
      show dihParity (n + 1) g = 1 ↔ dihParity (e + 1) (dihRed hd g) = 1
      erw [dihParity_dihRed hd g])
    (sfiberEquiv hd _ (MonoidHom.id _) (χf n) (r 1) rfl (hχr n) _ (MonoidHom.id _) (χf e) (r 1) rfl
      (hχr e))
    (sfiberEquiv_smul hd _ (MonoidHom.id _) (χf n) (r 1) rfl (hχr n) _ (MonoidHom.id _) (χf e)
      (r 1) rfl (hχr e) (dihRed hd) (fun _ => rfl) (hχred hd))

include hχred in
/-- **All orbits: `T(k) = Σ_{p ∣ k} T_prim(p)`.** -/
theorem total_eq_sum_prim (n : ℕ) :
    optCount n (DihedralGroup (n + 1)) (MonoidHom.id _) (χf n) =
      ∑ d ∈ (n + 1).divisors, primCount χf hχr (d - 1) := by
  rw [optCount, card_orbits_eq_sum_speriod n _ (MonoidHom.id _) (χf n) (r 1) rfl (hχr n)]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := Nat.pos_of_mem_divisors hd; omega⟩
  rw [Nat.add_sub_cancel]
  exact types_count χf hχr hχred (Nat.dvd_of_mem_divisors hd)

include hχred in
/-- **Achiral orbits: `A(k) = Σ_{p ∣ k} a(p)`.** -/
theorem totalAch_eq_sum_prim (n : ℕ) :
    totalAch χf n = ∑ d ∈ (n + 1).divisors, primAch χf hχr (d - 1) := by
  rw [totalAch, numAchiral_eq_sum_fibers _ _ (speriodX n _ (MonoidHom.id _) (χf n) (r 1))
    (speriodX_smul n _ _ _ (r 1) rfl (hχr n)) _ fun c => speriod_mem_divisors n _ _ _ (r 1) rfl
      (hχr n) c.1]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := Nat.pos_of_mem_divisors hd; omega⟩
  rw [Nat.add_sub_cancel]
  exact types_achiral χf hχr hχred (Nat.dvd_of_mem_divisors hd)

include hχred in
/-- **Chiral orbits of length `n + 1` and minimal period `e + 1`**: the primitive
orbits of length `e + 1` minus the achiral ones. -/
theorem types_chiral {n e : ℕ} (hd : e + 1 ∣ n + 1) :
    numChiral (X := Fib χf hχr n (e + 1)) (rotSub n (χf n))
        (Subgroup.normal_of_index_eq_two (rotSub_index n (χf n))) =
      primCount χf hχr e - primAch χf hχr e := by
  have h := numAchiral_add_numChiral (X := Fib χf hχr n (e + 1)) (rotSub n (χf n))
    (rotSub_index n (χf n))
  rw [types_count χf hχr hχred hd, types_achiral χf hχr hχred hd] at h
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

variable (χf : ∀ n, DihedralGroup (n + 1) →* Multiplicative (ZMod 2))
  (hχr : ∀ n, χf n (r 1) = 1)
  (hχred : ∀ {n e : ℕ} (hd : e + 1 ∣ n + 1) (h : DihedralGroup (n + 1)),
    χf e (dihRed hd h) = χf n h)

include hχred in
/-- **Achiral primitive orbits by Möbius inversion**: `a(k) = Σ_{ab = k} μ(a) A(b)`. -/
theorem primAch_moebius (k : ℕ) (hk : 0 < k) :
    (primAch χf hχr (k - 1) : ℤ) =
      ∑ x ∈ k.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) *
        (totalAch χf (x.2 - 1) : ℤ) := by
  refine ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (primAch χf hχr (d - 1) : ℤ))
    (g := fun k => (totalAch χf (k - 1) : ℤ))).1 (fun m hm => ?_) k hk).symm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, totalAch_eq_sum_prim χf hχr hχred, Nat.cast_sum]

include hχred in
/-- **Primitive orbits by Möbius inversion**: `T_prim(k) = Σ_{ab = k} μ(a) T(b)`. -/
theorem primCount_moebius (k : ℕ) (hk : 0 < k) :
    (primCount χf hχr (k - 1) : ℤ) =
      ∑ x ∈ k.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) *
        (optCount (x.2 - 1) (DihedralGroup (x.2 - 1 + 1)) (MonoidHom.id _) (χf (x.2 - 1)) : ℤ) := by
  refine ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (primCount χf hχr (d - 1) : ℤ))
    (g := fun k => (optCount (k - 1) (DihedralGroup (k - 1 + 1)) (MonoidHom.id _) (χf (k - 1)) : ℤ))).1
    (fun m hm => ?_) k hk).symm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, total_eq_sum_prim χf hχr hχred, Nat.cast_sum]

end Moebius

/-- The non-polar option for every period. -/
abbrev χF : ∀ n, DihedralGroup (n + 1) →* Multiplicative (ZMod 2) := fun _ => 1
/-- The Hägg-type option for every period. -/
abbrev χX : ∀ n, DihedralGroup (n + 1) →* Multiplicative (ZMod 2) := fun n => dihParity (n + 1)

/-- Primitive non-polar orbits of length `e + 1`. -/
noncomputable abbrev primF (e : ℕ) : ℕ := primCount χF (fun _ => rfl) e
/-- Achiral primitive non-polar orbits of length `e + 1`. -/
noncomputable abbrev primFA (e : ℕ) : ℕ := primAch χF (fun _ => rfl) e
/-- Primitive Hägg-type orbits of length `e + 1`. -/
noncomputable abbrev primX (e : ℕ) : ℕ := primCount χX (fun _ => rfl) e
/-- Achiral primitive Hägg-type orbits of length `e + 1`. -/
noncomputable abbrev primXA (e : ℕ) : ℕ := primAch χX (fun _ => rfl) e

lemma flips_eq_sum_primF (n : ℕ) : flips n = ∑ d ∈ (n + 1).divisors, primF (d - 1) :=
  total_eq_sum_prim χF (fun _ => rfl) (fun _ _ => rfl) n
lemma achF_eq_sum_primFA (n : ℕ) : totalAch χF n = ∑ d ∈ (n + 1).divisors, primFA (d - 1) :=
  totalAch_eq_sum_prim χF (fun _ => rfl) (fun _ _ => rfl) n
lemma haggs_eq_sum_primX (n : ℕ) : haggs n = ∑ d ∈ (n + 1).divisors, primX (d - 1) :=
  total_eq_sum_prim χX (fun _ => rfl) (fun hd h => dihParity_dihRed hd h) n
lemma achX_eq_sum_primXA (n : ℕ) : totalAch χX n = ∑ d ∈ (n + 1).divisors, primXA (d - 1) :=
  totalAch_eq_sum_prim χX (fun _ => rfl) (fun hd h => dihParity_dihRed hd h) n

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

theorem aF_val_1 : totalAch χF 0 = 2 := by
  have h : (0 + 1) * totalAch χF 0 = 2 := (flips_achiral 0).trans (by decide)
  omega

theorem aF_val_2 : totalAch χF 1 = 3 := by
  have h : (1 + 1) * totalAch χF 1 = 6 := (flips_achiral 1).trans (by decide)
  omega

theorem aF_val_3 : totalAch χF 2 = 4 := by
  have h : (2 + 1) * totalAch χF 2 = 12 := (flips_achiral 2).trans (by decide)
  omega

theorem aF_val_4 : totalAch χF 3 = 6 := by
  have h : (3 + 1) * totalAch χF 3 = 24 := (flips_achiral 3).trans (by decide)
  omega

theorem aF_val_5 : totalAch χF 4 = 8 := by
  have h : (4 + 1) * totalAch χF 4 = 40 := (flips_achiral 4).trans (by decide)
  omega

theorem aF_val_6 : totalAch χF 5 = 12 := by
  have h : (5 + 1) * totalAch χF 5 = 72 := (flips_achiral 5).trans (by decide)
  omega

theorem aF_val_7 : totalAch χF 6 = 16 := by
  have h : (6 + 1) * totalAch χF 6 = 112 := (flips_achiral 6).trans (by decide)
  omega

theorem aF_val_8 : totalAch χF 7 = 24 := by
  have h : (7 + 1) * totalAch χF 7 = 192 := (flips_achiral 7).trans (by decide)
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

theorem aX_val_1 : totalAch χX 0 = 0 := by
  have h : (0 + 1) * totalAch χX 0 = 0 := (haggs_achiral 0).trans (by decide)
  omega

theorem aX_val_2 : totalAch χX 1 = 1 := by
  have h : (1 + 1) * totalAch χX 1 = 2 := (haggs_achiral 1).trans (by decide)
  omega

theorem aX_val_3 : totalAch χX 2 = 0 := by
  have h : (2 + 1) * totalAch χX 2 = 0 := (haggs_achiral 2).trans (by decide)
  omega

theorem aX_val_4 : totalAch χX 3 = 2 := by
  have h : (3 + 1) * totalAch χX 3 = 8 := (haggs_achiral 3).trans (by decide)
  omega

theorem aX_val_5 : totalAch χX 4 = 0 := by
  have h : (4 + 1) * totalAch χX 4 = 0 := (haggs_achiral 4).trans (by decide)
  omega

theorem aX_val_6 : totalAch χX 5 = 4 := by
  have h : (5 + 1) * totalAch χX 5 = 24 := (haggs_achiral 5).trans (by decide)
  omega

theorem aX_val_7 : totalAch χX 6 = 0 := by
  have h : (6 + 1) * totalAch χX 6 = 0 := (haggs_achiral 6).trans (by decide)
  omega

theorem aX_val_8 : totalAch χX 7 = 8 := by
  have h : (7 + 1) * totalAch χX 7 = 64 := (haggs_achiral 7).trans (by decide)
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
