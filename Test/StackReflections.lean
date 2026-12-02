module

public import Test.StackTypes

/-!
# Test: the two classes of reflections

For an even period `k`, the reflections `x ↦ -x - i` of `D_k` form two
conjugacy classes: through two layers (`i` even, two fixed positions) and
between layers (`i` odd, no fixed position). They refine the achiral orbit
types of `Test/StackTypes.lean`.

For the **Hägg type** the refinement is complete and uniform in `k`:

* a reflection through a layer never fixes a Hägg-type stack: it fixes that
  layer and swaps its choice (`hagg_refl_fix`);
* hence an achiral Hägg-type stack has an even period, and every reflection
  fixing it passes between layers (`hagg_achiral_type`).

So the orbit types of the Hägg type are: chiral of every period `p ∣ k`, and
achiral of even period `p` with reflections between layers only; there are
no achiral types through a layer and none of odd period.

## Main results

- **`hagg_refl_fix`**: if a reflection `x ↦ -x - i` fixes a Hägg-type stack,
  then `k` is even and `i` is odd.
- **`hagg_achiral_type`**: an achiral Hägg-type stack has even period and is
  fixed only by reflections between layers.
-/

@[expose] public section

namespace Strata.Test.Necklaces

open Strata Strata.Framework Strata.Alphabets Function DihedralGroup MulAction

section Hagg

variable (n : ℕ)

/-- The Hägg-type spec of period `n + 1`. -/
abbrev haggSpec : ColumnarSpec :=
  stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))

/-- **A reflection fixing a Hägg-type stack passes between layers**: `k` is even
and `i` odd. A reflection through a layer would fix that layer and swap its
choice. -/
theorem hagg_refl_fix (i : ZMod (n + 1)) (c : (haggSpec n).Chain (n + 1))
    (hc : (((1 : (haggSpec n).P), sr i) : (haggSpec n).P × (haggSpec n).K) • c = c) :
    Even (n + 1) ∧ Odd (ZMod.val i) := by
  have h := card_fix_refl_stack n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))
    (1, sr i) i rfl
  have hpos : 0 < Nat.card {c : (haggSpec n).Chain (n + 1) //
      c ∈ (stackRows n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))).chains (n + 1) ∧
        (((1 : (haggSpec n).P), sr i) : (haggSpec n).P × (haggSpec n).K) • c = c} :=
    Nat.card_pos_iff.2 ⟨⟨⟨c, fun _ => trivial, hc⟩⟩, inferInstance⟩
  rw [h, show colourFix (dihParity (n + 1) (sr i)) = 0 from rfl] at hpos
  by_cases hk : Even (n + 1)
  · refine ⟨hk, Nat.not_even_iff_odd.1 fun hi => ?_⟩
    simp [hk, hi] at hpos
  · exfalso
    have h1 : (n + 1) % 2 = 1 := by obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.1 hk; omega
    simp [hk, h1] at hpos

/-- `m` rotation steps, as one group element. -/
lemma srotElt_pow (m : ℕ) :
    (srotElt n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1)) (r 1)) ^ m =
      (((1 : (haggSpec n).P), r (m : ZMod (n + 1))) : (haggSpec n).P × (haggSpec n).K) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, ih]
    show ((1 : (haggSpec n).P) * 1, r (m : ZMod (n + 1)) * r 1) = _
    rw [mul_one]
    congr 1
    erw [r_mul_r, Nat.cast_succ]

/-- **An achiral Hägg-type stack has an even period and is fixed only by
reflections between layers.** -/
theorem hagg_achiral_type (c : (haggSpec n).Chain (n + 1)) (i : ZMod (n + 1))
    (hc : (((1 : (haggSpec n).P), sr i) : (haggSpec n).P × (haggSpec n).K) • c = c) :
    Even (n + 1) ∧
      Even (speriod n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1)) (r 1) c) ∧
      ∀ j : ZMod (n + 1),
        (((1 : (haggSpec n).P), sr j) : (haggSpec n).P × (haggSpec n).K) • c = c → Odd (ZMod.val j) := by
  obtain ⟨hk, hi⟩ := hagg_refl_fix n i c hc
  refine ⟨hk, ?_, fun j hj => (hagg_refl_fix n j c hj).2⟩
  set p := speriod n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1)) (r 1) c
  -- the rotation by `p` fixes `c`
  have hp : (((1 : (haggSpec n).P), r (p : ZMod (n + 1))) :
      (haggSpec n).P × (haggSpec n).K) • c = c := by
    rw [← srotElt_pow]
    have := isPeriodicPt_minimalPeriod
      (srotElt n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1)) (r 1) • ·) c
    rwa [IsPeriodicPt, IsFixedPt, smul_iterate] at this
  -- so does the reflection `x ↦ -x - (i + p)`
  have hip : (((1 : (haggSpec n).P), sr (i + (p : ZMod (n + 1)))) :
      (haggSpec n).P × (haggSpec n).K) • c = c := by
    have := congrArg ((((1 : (haggSpec n).P), sr i) : (haggSpec n).P × (haggSpec n).K) • ·) hp
    simp only [smul_smul, hc] at this
    rwa [show (((1 : (haggSpec n).P), sr i) : (haggSpec n).P × (haggSpec n).K) *
      (((1 : (haggSpec n).P), r (p : ZMod (n + 1))) : (haggSpec n).P × (haggSpec n).K) =
        (((1 : (haggSpec n).P), sr (i + (p : ZMod (n + 1)))) : (haggSpec n).P × (haggSpec n).K) by
        show ((1 : (haggSpec n).P) * 1, sr i * r (p : ZMod (n + 1))) = _
        rw [mul_one, sr_mul_r]
        rfl] at this
  have hip' := (hagg_refl_fix n _ c hip).2
  -- parities modulo an even `k`
  obtain ⟨t, ht⟩ := hk
  have hmod : ∀ a : ℕ, a % (n + 1) % 2 = a % 2 := fun a =>
    Nat.mod_mod_of_dvd a ⟨t, by omega⟩
  rw [Nat.odd_iff] at hi hip'
  rw [ZMod.val_add, ZMod.val_natCast, hmod, Nat.add_mod, hmod, ← Nat.add_mod] at hip'
  rw [Nat.even_iff]
  omega

end Hagg

/-- info: 'Strata.Test.Necklaces.hagg_achiral_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hagg_achiral_type

end Strata.Test.Necklaces
