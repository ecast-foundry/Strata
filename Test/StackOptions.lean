module

public import Test.NecklaceForms

/-!
# Test: the five options for periodic binary stacks

Periodic binary stacks of period `k` up to rotation, with or without
turning over (`F`) and swapping the two stacking choices (`C`). Besides
`R + C` and `R + F + C` (`Test/Necklaces.lean`, `Test/NecklaceForms.lean`),
three options:

| option | group | layers |
|---|---|---|
| `R` | `ℤ/k` | polar, choices distinguishable |
| `R + F` | `D_k` | non-polar |
| `R + FC` | `D_k`, turning over swaps the choices | Hägg type (OEIS A053656) |

The last one is the stacking of close packings in Hägg's `±` notation:
reading the stack upside down reverses the order **and** exchanges `+` and
`−`. It is the periodic analogue of the buckled options of JAM, where the
flip of the stack also flips the tokens.

All three are one spec, `stackSpec n H ρ κ`: the group `H` acts on the
positions through `ρ : H →* D_k` and on the two choices through
`κ : H →* ℤ/2`.

## Main results

- `card_semiconj_rot`, `card_semiconj_refl`: intertwining a rotation or a
  reflection of the positions, for any map `f` (from the framework's cycle
  lemmas).
- **`rots_closed`**: `k · R(k) = Σ_{d ∣ k} φ(d) 2^(k/d)` (OEIS A000031).
- **`flips_closed`**: `2k · F(k) = Σ_{d ∣ k} φ(d) 2^(k/d) + k · 2^((k+1)/2)` for
  odd `k`, `… + (k/2)(2^(k/2+1) + 2^(k/2))` for even `k` (OEIS A000029).
- **`haggs_closed`**: `2k · X(k) = Σ_{d ∣ k} φ(d) 2^(k/d) + [k even] (k/2) 2^(k/2)`
  (OEIS A053656: bracelets whose beads switch colour when turned over;
  equivalently `X(k) = R(k)/2 + [k even] 2^(k/2 - 2)`).
- **`haggs_eq_necklaces_of_odd`**: for odd `k`, Hägg-type stacks are as
  many as stacks up to rotation and exchange of the two choices
  (`X(k) = N(k)`).
-/

@[expose] public section

namespace Strata.Test.Necklaces

open Strata Strata.Framework Function DihedralGroup MulAction

/-! ## Intertwining rotations and reflections -/

section Semiconj

variable {Y : Type*} (f : Y → Y)

/-- **Rotations**: `ord(a)`-cycles, `k / ord(a)` of them. -/
lemma card_semiconj_rot (n : ℕ) (a : ZMod (n + 1)) :
    Nat.card {c : Fin (n + 1) → Y // Semiconj c (Equiv.addRight a : Equiv.Perm (ZMod (n + 1))) f} =
      Nat.card {y // f^[addOrderOf a] y = y} ^ ((n + 1) / addOrderOf a) := by
  refine (card_semiconj (τ := (Equiv.addRight a : Equiv.Perm (ZMod (n + 1)))) (f := f)).trans ?_
  refine (prod_cycles_of_period_eq (Equiv.addRight a : Equiv.Perm (ZMod (n + 1)))
    (fun x => minimalPeriod_add a x) (fun m => Nat.card {y // f^[m] y = y})).trans ?_
  rw [Nat.card_eq_fintype_card (α := ZMod (n + 1)), ZMod.card]

/-- **Reflections** `x ↦ -x - i`: conjugate to `x ↦ -x` (even `k`, even `i`:
two fixed positions) or to the reversal `Fin.rev`. -/
lemma card_semiconj_refl (n : ℕ) (i : ZMod (n + 1)) :
    Nat.card {c : Fin (n + 1) → Y // Semiconj c (refl (n + 1) i) f} =
      if Even (n + 1) ∧ Even (ZMod.val i) then
        Nat.card {y // f y = y} ^ 2 * Nat.card {y // f (f y) = y} ^ ((n + 1 - 2) / 2)
      else Nat.card {y // f (f y) = y} ^ ((n + 1) / 2) * Nat.card {y // f y = y} ^ ((n + 1) % 2) := by
  split_ifs with hc
  · obtain ⟨⟨m', hm'⟩, ⟨q, hq⟩⟩ := hc
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨(n - 1) / 2, by omega⟩
    have hi : refl (2 * m + 1 + 1) i = Equiv.addRight (-(q : ZMod (2 * m + 1 + 1))) *
        refl (2 * m + 1 + 1) 0 * (Equiv.addRight (-(q : ZMod (2 * m + 1 + 1))))⁻¹ := by
      rw [refl_conj]
      congr 1
      rw [← ZMod.natCast_zmod_val i, hq]
      push_cast
      ring
    rw [hi]
    refine (card_semiconj_conj (ι := Fin (2 * m + 1 + 1)) (τ := refl (2 * m + 1 + 1) 0)
      (f := f) (Equiv.addRight (-(q : ZMod (2 * m + 1 + 1))))).trans ?_
    refine (card_semiconj_involution (ι := Fin (2 * m + 1 + 1)) (refl (2 * m + 1 + 1) 0)
      f (refl_mul_self _ _)).trans ?_
    erw [card_fixed_refl_zero m]
    rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
  · have hj : ∃ j : ZMod (n + 1), (1 : ZMod (n + 1)) - 2 * j = i := by
      by_cases hk : Even (n + 1)
      · have hodd : ¬ Even (ZMod.val i) := fun h => hc ⟨hk, h⟩
        obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.1 hodd
        refine ⟨-(q : ZMod (n + 1)), ?_⟩
        rw [← ZMod.natCast_zmod_val i, hq]
        push_cast
        ring
      · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hk
        refine ⟨((m + 1 : ℕ) : ZMod (n + 1)) * (1 - i), ?_⟩
        have h2 : (2 : ZMod (n + 1)) * ((m + 1 : ℕ) : ZMod (n + 1)) = 1 := by
          have e : 2 * (m + 1) = n + 1 + 1 := by omega
          have h0 : (n : ZMod (n + 1)) + 1 = 0 := by exact_mod_cast ZMod.natCast_self (n + 1)
          have := congrArg (fun t : ℕ => (t : ZMod (n + 1))) e
          simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at this
          rw [Nat.cast_add, Nat.cast_one, this, h0, zero_add]
        rw [← mul_assoc, h2, one_mul]
        ring
    obtain ⟨j, hj⟩ := hj
    have hi : refl (n + 1) i = Equiv.addRight j * refl (n + 1) 1 * (Equiv.addRight j)⁻¹ := by
      rw [refl_conj, hj]
    rw [hi]
    refine (card_semiconj_conj (ι := Fin (n + 1)) (τ := refl (n + 1) 1)
      (f := f) (Equiv.addRight j)).trans ?_
    rw [refl_one_eq_rev, card_semiconj_rev]

end Semiconj

/-! ## The spec -/

/-- **The parity of a symmetry of the period**: `1` for rotations, `v` for
reflections. -/
def dihParity (k : ℕ) : DihedralGroup k →* Multiplicative (ZMod 2) where
  toFun
    | r _ => 1
    | sr _ => Z2.v
  map_one' := by rw [one_def]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j
    · rfl
    · rfl
    · rfl
    · show (1 : Multiplicative (ZMod 2)) = Z2.v * Z2.v
      decide

section Spec

variable (n : ℕ) (H : Type) [Group H] (ρ : H →* DihedralGroup (n + 1))
  (κ : H →* Multiplicative (ZMod 2))

/-- **Periodic binary stacks of period `n + 1`**: one site, alphabet `Bool`,
layer group `H`, acting on the positions through `ρ` and on the two choices
through `κ` (`κ h = v` swaps them). -/
def stackSpec : ProductSpec where
  A := Bool
  r := 1
  P := Equiv.Perm (Fin 1)
  K := H
  colAct := MonoidHom.id _
  atomAct := (involutionHom (Equiv.swap false true) (Equiv.swap_mul_self false true)).comp κ
  layerAct k' := (layerDih n k').comp ρ

instance : Fintype (stackSpec n H ρ κ).A := inferInstanceAs (Fintype Bool)
instance : DecidableEq (stackSpec n H ρ κ).A := inferInstanceAs (DecidableEq Bool)
instance : Fintype (stackSpec n H ρ κ).P := inferInstanceAs (Fintype (Equiv.Perm (Fin 1)))
instance : DecidableEq (stackSpec n H ρ κ).P := inferInstanceAs (DecidableEq (Equiv.Perm (Fin 1)))
instance : Subsingleton (stackSpec n H ρ κ).P := inferInstanceAs (Subsingleton (Equiv.Perm (Fin 1)))
instance [Fintype H] : Fintype (stackSpec n H ρ κ).K := inferInstanceAs (Fintype H)

/-- Every row is valid. -/
abbrev stackRows : RowSystem (stackSpec n H ρ κ) := ⊤

/-- The only site. -/
def site1 : Fin (stackSpec n H ρ κ).r := ⟨0, show 0 < 1 from Nat.one_pos⟩

lemma eq_site1 (j : Fin (stackSpec n H ρ κ).r) : j = site1 n H ρ κ :=
  Fin.ext (by have := j.isLt; change j.val < 1 at this; change j.val = 0; omega)

lemma stack_layerAct (t : (stackSpec n H ρ κ).K) :
    ((stackSpec n H ρ κ).layerAct (n + 1) t : Equiv.Perm (ZMod (n + 1))) = dihPerm (n + 1) (ρ t) := by
  ext y
  simp [stackSpec, layerDih, dihAct]
  rfl

/-- **Fixed rows**: both rows if `κ` does not swap, none otherwise. -/
lemma card_fixedRows_stack (g : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K) :
    Nat.card {w : stackRows n H ρ κ // g • w = w} = colourFix (κ g.2) := by
  have h2 : ∀ x : (stackSpec n H ρ κ).Row, (g • x) (site1 n H ρ κ) =
      involutionHom (Equiv.swap false true) (Equiv.swap_mul_self false true) (κ g.2)
        (x (site1 n H ρ κ)) := fun x => by
    rw [ProductSpec.row_smul_apply,
      eq_site1 n H ρ κ (((stackSpec n H ρ κ).colAct g.1)⁻¹ (site1 n H ρ κ))]
    rfl
  have e : {w : stackRows n H ρ κ // g • w = w} ≃
      {b : Bool // involutionHom (Equiv.swap false true) (Equiv.swap_mul_self false true) (κ g.2) b
        = b} :=
    { toFun := fun w => ⟨w.1.1 (site1 n H ρ κ), by
        have := congrArg (fun x : stackRows n H ρ κ => x.1 (site1 n H ρ κ)) w.2
        exact (h2 w.1).symm.trans this⟩
      invFun := fun b => ⟨⟨fun _ => b.1, trivial⟩, by
        apply Subtype.ext
        funext j
        rw [eq_site1 n H ρ κ j]
        exact (h2 _).trans b.2⟩
      left_inv := fun w => by
        apply Subtype.ext
        apply Subtype.ext
        funext j
        rw [eq_site1 n H ρ κ j]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  rcases Z2.eq_one_or_eq_v (κ g.2) with h | h
  · rw [h, involutionHom_one, show colourFix 1 = 2 from rfl, Nat.card_eq_fintype_card]
    decide
  · rw [h, involutionHom_v, show colourFix Z2.v = 0 from rfl, Nat.card_eq_fintype_card]
    decide

/-- **Fixed stacks of a rotation by `a`.** -/
lemma card_fix_rot_stack (g : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K) (a : ZMod (n + 1))
    (hg : ρ g.2 = r a) :
    Nat.card {c : (stackSpec n H ρ κ).Chain (n + 1) //
        c ∈ (stackRows n H ρ κ).chains (n + 1) ∧ g • c = c} =
      colourFix (κ g.2 ^ addOrderOf a) ^ ((n + 1) / addOrderOf a) := by
  have hτ : (stackSpec n H ρ κ).layerAct (n + 1) g.2 = Equiv.addRight a := by
    rw [stack_layerAct, hg]
    rfl
  rw [ProductSpec.card_fixed_chains_eq_semiconj _ g, hτ]
  refine (card_semiconj_rot (fun w : stackRows n H ρ κ => g • w) n a).trans ?_
  simp only [smul_iterate]
  rw [card_fixedRows_stack, Prod.pow_snd, show κ (g.2 ^ addOrderOf a) = κ g.2 ^ addOrderOf a from
    map_pow κ g.2 _]

/-- **Fixed stacks of a reflection `x ↦ -x - i`.** -/
lemma card_fix_refl_stack (g : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K) (i : ZMod (n + 1))
    (hg : ρ g.2 = sr i) :
    Nat.card {c : (stackSpec n H ρ κ).Chain (n + 1) //
        c ∈ (stackRows n H ρ κ).chains (n + 1) ∧ g • c = c} =
      if Even (n + 1) ∧ Even (ZMod.val i) then colourFix (κ g.2) ^ 2 * 2 ^ ((n + 1 - 2) / 2)
      else 2 ^ ((n + 1) / 2) * colourFix (κ g.2) ^ ((n + 1) % 2) := by
  have hτ : (stackSpec n H ρ κ).layerAct (n + 1) g.2 = refl (n + 1) i := by
    rw [stack_layerAct, hg]
  have hf2 : Nat.card {w : stackRows n H ρ κ // g • g • w = w} = 2 := by
    have h := card_fixedRows_stack n H ρ κ (g * g)
    simp only [mul_smul] at h
    rw [h, Prod.snd_mul, show κ (g.2 * g.2) = κ g.2 * κ g.2 from map_mul κ _ _]
    rcases Z2.eq_one_or_eq_v (κ g.2) with h' | h' <;> rw [h'] <;> decide
  rw [ProductSpec.card_fixed_chains_eq_semiconj _ g, hτ]
  refine (card_semiconj_refl (fun w : stackRows n H ρ κ => g • w) n i).trans ?_
  rw [card_fixedRows_stack, hf2]

end Spec

/-! ## Burnside for the options -/

/-- The number of orbits of an option. -/
noncomputable abbrev optCount (n : ℕ) (H : Type) [Group H] (ρ : H →* DihedralGroup (n + 1))
    (κ : H →* Multiplicative (ZMod 2)) : ℕ :=
  Nat.card (Quotient (orbitRel ((stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K)
    ((stackRows n H ρ κ).chains (n + 1))))

lemma burnside_stack (n : ℕ) (H : Type) [Group H] [Fintype H] (ρ : H →* DihedralGroup (n + 1))
    (κ : H →* Multiplicative (ZMod 2)) :
    optCount n H ρ κ * Nat.card H =
      ∑ h : H, Nat.card {c : (stackSpec n H ρ κ).Chain (n + 1) //
        c ∈ (stackRows n H ρ κ).chains (n + 1) ∧
          (((1 : (stackSpec n H ρ κ).P), h) : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K) • c = c} := by
  have hG : Nat.card ((stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K) = Nat.card H := by
    rw [Nat.card_prod, show Nat.card (stackSpec n H ρ κ).P = 1 from Nat.card_unique, one_mul]
    rfl
  rw [← hG, ProductSpec.burnside_fixed, Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ (1 : (stackSpec n H ρ κ).P)]
  rfl

/-- Sum over `ℤ/(2m+2)` of a function of the parity. -/
lemma sum_parity (m A B : ℕ) :
    ∑ i : ZMod (2 * m + 1 + 1), (if Even (ZMod.val i) then A else B) = (m + 1) * (A + B) := by
  change ∑ i : Fin (2 * m + 1 + 1), (if Even (i : ℕ) then A else B) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if Even j then A else B)]
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
    have h2 : ¬ Even (2 * m + 1 + 1 + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m + 1, by ring⟩
    simp only [h1, h2, ↓reduceIte]
    ring

/-! ## `R`: rotations only (OEIS A000031) -/

/-- Stacks up to rotation only. -/
noncomputable abbrev rots (n : ℕ) : ℕ :=
  optCount n (Multiplicative (ZMod (n + 1))) (rotHom (n + 1)) 1

/-- **`k · R(k) = Σ_{d ∣ k} φ(d) 2^(k/d)`.** -/
theorem rots_closed (n : ℕ) :
    rots n * (n + 1) = ∑ d ∈ (n + 1).divisors, Nat.totient d * 2 ^ ((n + 1) / d) := by
  have h := burnside_stack n (Multiplicative (ZMod (n + 1))) (rotHom (n + 1)) 1
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at h
  rw [rots, h]
  refine (Finset.sum_congr rfl fun a _ =>
    card_fix_rot_stack n _ (rotHom (n + 1)) 1 (1, a) (Multiplicative.toAdd a) rfl).trans ?_
  rw [← sum_addOrderOf (n + 1) (fun d => 2 ^ ((n + 1) / d))]
  exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun a => by simp [colourFix]

/-! ## `R + F` and `R + FC` -/

/-- Rotation and reflection parts of a sum over `D_{n+1}`. -/
lemma sum_dihedral {M : Type*} [AddCommMonoid M] (n : ℕ) (f : DihedralGroup (n + 1) → M) :
    ∑ h, f h = ∑ a : ZMod (n + 1), f (r a) + ∑ i : ZMod (n + 1), f (sr i) := by
  rw [← Fintype.sum_equiv DihedralGroup.equivSum.symm _ _ fun _ => rfl, Fintype.sum_sum_type]
  rfl

/-- Non-polar stacks: turning over allowed. -/
noncomputable abbrev flips (n : ℕ) : ℕ :=
  optCount n (DihedralGroup (n + 1)) (MonoidHom.id _) 1

/-- Hägg-type stacks: turning over exchanges the two choices. -/
noncomputable abbrev haggs (n : ℕ) : ℕ :=
  optCount n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))

/-- The rotations of `D_{n+1}`, for an option whose rotations do not swap. -/
lemma rot_part (n : ℕ) (κ : DihedralGroup (n + 1) →* Multiplicative (ZMod 2))
    (hκ : ∀ a, κ (r a) = 1) :
    ∑ a : ZMod (n + 1), Nat.card {c : (stackSpec n _ (MonoidHom.id _) κ).Chain (n + 1) //
        c ∈ (stackRows n _ (MonoidHom.id _) κ).chains (n + 1) ∧
          (((1 : (stackSpec n _ (MonoidHom.id _) κ).P), r a) :
            (stackSpec n _ (MonoidHom.id _) κ).P × (stackSpec n _ (MonoidHom.id _) κ).K) • c = c} =
      ∑ d ∈ (n + 1).divisors, Nat.totient d * 2 ^ ((n + 1) / d) := by
  rw [Finset.sum_congr rfl fun a _ =>
    card_fix_rot_stack n _ (MonoidHom.id _) κ (1, r a) a rfl]
  simp only [hκ, one_pow]
  exact sum_addOrderOf (n + 1) (fun d => 2 ^ ((n + 1) / d))

/-- The reflections of `R + F`: `Σ_i |Fix(sr i)|`. -/
lemma flips_refl_sum (n : ℕ) :
    ∑ i : ZMod (n + 1), Nat.card {c : (stackSpec n _ (MonoidHom.id _) 1).Chain (n + 1) //
        c ∈ (stackRows n (DihedralGroup (n + 1)) (MonoidHom.id _) 1).chains (n + 1) ∧
          (((1 : (stackSpec n _ (MonoidHom.id _) 1).P), sr i) :
            (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) 1).P ×
              (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) 1).K) • c = c} =
      if Even (n + 1) then (n + 1) / 2 * (2 ^ ((n + 1) / 2 + 1) + 2 ^ ((n + 1) / 2))
      else (n + 1) * 2 ^ ((n + 1) / 2 + 1) := by
  rw [Finset.sum_congr rfl fun i _ =>
    card_fix_refl_stack n _ (MonoidHom.id _) 1 (1, sr i) i rfl]
  simp only [MonoidHom.one_apply, show colourFix 1 = 2 from rfl]
  rcases Nat.even_or_odd (n + 1) with he | ho
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨(n - 1) / 2, by obtain ⟨t, ht⟩ := he; omega⟩
    simp only [he, true_and, ↓reduceIte]
    rw [sum_parity, show (2 * m + 1 + 1 - 2) / 2 = m by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1) % 2 = 0 by omega]
    ring
  · have hne : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 ho
    simp only [hne, false_and, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul]
    rw [show (n + 1) % 2 = 1 by obtain ⟨t, ht⟩ := ho; omega]
    ring

/-- The reflections of `R + FC`: only those through no position (odd `i`,
even `k`) fix anything. -/
lemma haggs_refl_sum (n : ℕ) :
    ∑ i : ZMod (n + 1), Nat.card {c : (stackSpec n _ (MonoidHom.id _) (dihParity (n + 1))).Chain
        (n + 1) //
        c ∈ (stackRows n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))).chains
          (n + 1) ∧
          (((1 : (stackSpec n _ (MonoidHom.id _) (dihParity (n + 1))).P), sr i) :
            (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))).P ×
              (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))).K) • c = c} =
      if Even (n + 1) then (n + 1) / 2 * 2 ^ ((n + 1) / 2) else 0 := by
  rw [Finset.sum_congr rfl fun i _ =>
    card_fix_refl_stack n _ (MonoidHom.id _) (dihParity (n + 1)) (1, sr i) i rfl]
  simp only [show dihParity (n + 1) (sr _) = Z2.v from rfl,
    show colourFix Z2.v = 0 from rfl]
  rcases Nat.even_or_odd (n + 1) with he | ho
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨(n - 1) / 2, by obtain ⟨t, ht⟩ := he; omega⟩
    simp only [he, true_and, ↓reduceIte]
    rw [sum_parity, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1) % 2 = 0 by omega]
    ring
  · have hne : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 ho
    simp only [hne, false_and, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul]
    rw [show (n + 1) % 2 = 1 by obtain ⟨t, ht⟩ := ho; omega]
    ring

/-- **`2k · F(k) = Σ_{d ∣ k} φ(d) 2^(k/d) + k · 2^(k/2 + 1)` (odd `k`) or
`… + (k/2)(2^(k/2+1) + 2^(k/2))` (even `k`).** -/
theorem flips_closed (n : ℕ) :
    flips n * (2 * (n + 1)) =
      (∑ d ∈ (n + 1).divisors, Nat.totient d * 2 ^ ((n + 1) / d)) +
        if Even (n + 1) then (n + 1) / 2 * (2 ^ ((n + 1) / 2 + 1) + 2 ^ ((n + 1) / 2))
        else (n + 1) * 2 ^ ((n + 1) / 2 + 1) := by
  have h := burnside_stack n (DihedralGroup (n + 1)) (MonoidHom.id _) 1
  rw [Nat.card_eq_fintype_card, DihedralGroup.card] at h
  rw [flips, h, sum_dihedral, rot_part n 1 fun _ => rfl, flips_refl_sum]

/-- **`2k · X(k) = Σ_{d ∣ k} φ(d) 2^(k/d) + [k even] (k/2) 2^(k/2)`.** Only the
reflections through no position (odd `i`, even `k`) fix Hägg-type stacks. -/
theorem haggs_closed (n : ℕ) :
    haggs n * (2 * (n + 1)) =
      (∑ d ∈ (n + 1).divisors, Nat.totient d * 2 ^ ((n + 1) / d)) +
        if Even (n + 1) then (n + 1) / 2 * 2 ^ ((n + 1) / 2) else 0 := by
  have h := burnside_stack n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))
  rw [Nat.card_eq_fintype_card, DihedralGroup.card] at h
  rw [haggs, h, sum_dihedral, rot_part n (dihParity (n + 1)) fun _ => rfl, haggs_refl_sum]

/-- **For odd `k`, Hägg-type stacks are as many as stacks up to rotation and
exchange of the two choices**: `X(k) = N(k)`. Every divisor of an odd `k`
is odd, so neither the even-order rotations (for `N`) nor the reflections
(for `X`) fix anything. -/
theorem haggs_eq_necklaces_of_odd (n : ℕ) (ho : Odd (n + 1)) : haggs n = necklaces n := by
  have h1 := haggs_closed n
  have h2 := necklaces_closed n
  have hne : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 ho
  have hd : ∀ d ∈ (n + 1).divisors, ¬ Even d := fun d hd he => by
    have := he.mul_right ((n + 1) / d)
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at this
    exact hne this
  simp only [hne, ↓reduceIte, add_zero] at h1
  have h3 : ∑ d ∈ (n + 1).divisors,
      Nat.totient d * (2 ^ ((n + 1) / d) + if Even d then 2 ^ ((n + 1) / d) else 0) =
      ∑ d ∈ (n + 1).divisors, Nat.totient d * 2 ^ ((n + 1) / d) :=
    Finset.sum_congr rfl fun d hdm => by simp [hd d hdm]
  rw [h3] at h2
  exact Nat.eq_of_mul_eq_mul_right (by omega) (h1.trans h2.symm)

/-- Cross-checks at `k = 8` with the enumeration of the five options. -/
example : rots 7 = 36 := by
  have h : rots 7 * (7 + 1) = 288 := (rots_closed 7).trans (by decide)
  omega

example : flips 7 = 30 := by
  have h : flips 7 * (2 * (7 + 1)) = 480 := (flips_closed 7).trans (by decide)
  omega

example : haggs 7 = 22 := by
  have h : haggs 7 * (2 * (7 + 1)) = 352 := (haggs_closed 7).trans (by decide)
  omega

/-- The equality fails for even `k`: at `k = 6` there are `9` Hägg-type stacks
but `8` necklaces with interchangeable choices. -/
example : haggs 5 = 9 ∧ necklaces 5 = 8 := by
  have h1 : haggs 5 * (2 * (5 + 1)) = 108 := (haggs_closed 5).trans (by decide)
  have h2 : necklaces 5 * (2 * (5 + 1)) = 96 := (necklaces_closed 5).trans (by decide)
  omega

/-- info: 'Strata.Test.Necklaces.haggs_eq_necklaces_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms haggs_eq_necklaces_of_odd

/-- info: 'Strata.Test.Necklaces.flips_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flips_closed

end Strata.Test.Necklaces
