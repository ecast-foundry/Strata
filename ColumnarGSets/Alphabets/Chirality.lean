module

public import ColumnarGSets.Alphabets.Marks
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# Chirality: the sign-twisted Burnside count (paper §5.4)

Let `G⁺ ≤ G` be a subgroup of index 2 (the kernel of a sign map
`ε : G → {±1}`): its elements are the *proper* symmetries, the others are
*improper* (they exchange enantiomers). A point `x` is **achiral** if some
improper symmetry fixes it, i.e. its stabilizer is not contained in `G⁺`
(in Fujita's terms, the orbit type is homospheric); otherwise it is
**chiral** (enantiospheric): its `G`-orbit splits into two `G⁺`-orbits,
the two enantiomers. Being achiral depends only on the orbit.

With `a` the number of achiral orbits and `c` the number of chiral ones
(enantiomeric pairs), the paper's Theorem `thm:chiral-split`

  `a = (1/|G|) Σ_g (1 − ε(g)) |Fix(g)|`,   `c = (1/|G|) Σ_g ε(g) |Fix(g)|`

reads, without division:

  `|G| · a = 2 · Σ_{g ∉ G⁺} |Fix(g)|`,
  `|G| · c + Σ_{g ∉ G⁺} |Fix(g)| = Σ_{g ∈ G⁺} |Fix(g)|`,
  `a + c = |X / G|`.

## Proof

Double counting of pairs `(g, x)` with `g • x = x` turns sums of fixed
points into sums of stabilizer sizes. At an achiral point, multiplying by
an improper element of the stabilizer exchanges its proper and improper
halves (`G⁺` has index 2), so exactly half of the stabilizer is improper;
at a chiral point none of it is. Burnside's lemma on the invariant subsets
of achiral and chiral points turns stabilizer sums into orbit counts.

## Main definitions

- `Achiral H x`; `achiralSub H`, the achiral points (a `SubMulAction`);
  `numAchiral`, `numChiral`: the numbers of achiral and chiral orbits.

## Main results

- **`card_mul_numAchiral`**, **`card_mul_numChiral`**,
  **`numAchiral_add_numChiral`**: the chiral/achiral split.

## References

- Paper §5.4, Thm `thm:chiral-split`, `rem:usci-cf`.
- Hässelbarth–Kerber; Fujita (sphericity).
-/

@[expose] public section

namespace ColumnarGSets.Alphabets

open MulAction

variable {G : Type*} [Group G] {X : Type*} [MulAction G X] (H : Subgroup G)

/-! ## Achiral points -/

/-- A point is **achiral** if some improper symmetry (outside `H`) fixes
it. -/
def Achiral (x : X) : Prop := ∃ g ∈ stabilizer G x, g ∉ H

variable {H}

lemma achiral_smul_of (hN : H.Normal) (g : G) {x : X} (hx : Achiral H x) :
    Achiral H (g • x) := by
  obtain ⟨s, hs, hsH⟩ := hx
  refine ⟨g * s * g⁻¹, ?_, fun h => hsH ?_⟩
  · rw [mem_stabilizer_iff] at hs ⊢
    rw [mul_smul, mul_smul, inv_smul_smul, hs]
  · have := hN.conj_mem _ h g⁻¹
    simpa [mul_assoc] using this

/-- Being achiral depends only on the orbit. -/
lemma achiral_smul_iff (hN : H.Normal) (g : G) (x : X) : Achiral H (g • x) ↔ Achiral H x :=
  ⟨fun h => by simpa using achiral_smul_of hN g⁻¹ h, achiral_smul_of hN g⟩

variable (H)

/-- The achiral points, an invariant subset. -/
def achiralSub (hN : H.Normal) : SubMulAction G X where
  carrier := {x | Achiral H x}
  smul_mem' g _ hx := achiral_smul_of hN g hx

/-- The number of achiral orbits. -/
noncomputable def numAchiral (hN : H.Normal) : ℕ :=
  Nat.card (Quotient (orbitRel G (achiralSub (X := X) H hN)))

/-- The number of chiral orbits (enantiomeric pairs). -/
noncomputable def numChiral (hN : H.Normal) : ℕ :=
  Nat.card (Quotient (orbitRel G (complSub (achiralSub (X := X) H hN))))

/-! ## Stabilizers: proper and improper parts -/

/-- The number of elements of the stabilizer of `x` satisfying `p`. -/
noncomputable def stabPart (x : X) (p : G → Prop) : ℕ := Nat.card {g : G // g • x = x ∧ p g}

variable [Finite G]

lemma stab_eq_add (x : X) :
    Nat.card {g : G // g • x = x} = stabPart x (· ∈ H) + stabPart x (· ∉ H) := by
  classical
  unfold stabPart
  rw [← Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumCompl (fun g : {g : G // g • x = x} => g.1 ∈ H)).symm.trans
    (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter _ (· ∈ H))
      (Equiv.subtypeSubtypeEquivSubtypeInter _ (· ∉ H))))

omit [Finite G] in
lemma stabPart_out_eq_zero {x : X} (hx : ¬ Achiral H x) : stabPart x (· ∉ H) = 0 := by
  unfold stabPart
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨g, hg, hgH⟩ => hx ⟨g, mem_stabilizer_iff.2 hg, hgH⟩⟩

omit [Finite G] in
/-- At an achiral point, half of the stabilizer is improper. -/
lemma stabPart_in_eq_out (hH : H.index = 2) {x : X} (hx : Achiral H x) :
    stabPart x (· ∈ H) = stabPart x (· ∉ H) := by
  obtain ⟨s, hs, hsH⟩ := hx
  rw [mem_stabilizer_iff] at hs
  unfold stabPart
  exact Nat.card_congr
    { toFun := fun g => ⟨s * g.1, by rw [mul_smul, g.2.1, hs], fun h =>
        hsH (((Subgroup.mul_mem_iff_of_index_two hH).1 h).2 g.2.2)⟩
      invFun := fun g => ⟨s⁻¹ * g.1, by rw [mul_smul, g.2.1, inv_smul_eq_iff, hs], by
        show s⁻¹ * g.1 ∈ H
        rw [Subgroup.mul_mem_iff_of_index_two hH, H.inv_mem_iff]
        exact iff_of_false hsH g.2.2⟩
      left_inv := fun g => Subtype.ext (inv_mul_cancel_left s g.1)
      right_inv := fun g => Subtype.ext (mul_inv_cancel_left s g.1) }

/-! ## Double counting and Burnside -/

variable [Fintype G]

omit [Finite G] in
/-- Double counting: fixed points of the elements satisfying `p`, summed,
equal stabilizer parts, summed. -/
lemma sum_fix_filter {Y : Type*} [MulAction G Y] [Fintype Y] (p : G → Prop) [DecidablePred p] :
    ∑ g ∈ Finset.univ.filter p, Nat.card {y : Y // g • y = y} =
      ∑ y : Y, Nat.card {g : G // g • y = y ∧ p g} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_filter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hp : p g <;> simp [hp]

omit [Finite G] in
/-- Burnside's lemma with `Nat.card`. -/
lemma burnside_nat (Y : Type*) [MulAction G Y] [Finite Y] :
    ∑ g : G, Nat.card {y : Y // g • y = y} =
      Nat.card (Quotient (orbitRel G Y)) * Nat.card G := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype (Quotient (orbitRel G Y)) := Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G Y
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← h]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show Nat.card {y : Y // g • y = y} = Nat.card (fixedBy Y g) from rfl,
    Nat.card_eq_fintype_card]

omit [Finite G] in
/-- On an invariant subset, orbits times `|G|` is the sum of stabilizer
sizes. -/
lemma orbits_mul_card_eq_sum_stab [Finite X] (S : SubMulAction G X) [Fintype S] :
    Nat.card (Quotient (orbitRel G S)) * Nat.card G =
      ∑ y : S, Nat.card {g : G // g • y.1 = y.1} := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [← burnside_nat, ← Finset.filter_true_of_mem (s := Finset.univ) (p := fun _ : G => True)
    (fun _ _ => trivial), sum_fix_filter]
  refine Finset.sum_congr rfl fun y _ => Nat.card_congr ?_
  exact
    { toFun := fun g => ⟨g.1, by have := congrArg Subtype.val g.2.1; rwa [SubMulAction.val_smul] at this⟩
      invFun := fun g => ⟨g.1, Subtype.ext (by rw [SubMulAction.val_smul]; exact g.2), trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ## The chiral/achiral split -/

variable [Finite X] (hH : H.index = 2)
include hH

/-- **Achiral orbits**: `|G| · a = 2 · Σ_{g ∉ G⁺} |Fix(g)|`. -/
theorem card_mul_numAchiral [DecidablePred (· ∈ H)] :
    Nat.card G * numAchiral (X := X) H (Subgroup.normal_of_index_eq_two hH) =
      2 * ∑ g ∈ Finset.univ.filter (· ∉ H), Nat.card {x : X // g • x = x} := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  set hN := Subgroup.normal_of_index_eq_two hH
  rw [sum_fix_filter, ← Fintype.sum_subtype_add_sum_subtype (fun x : X => x ∈ achiralSub H hN)]
  have h0 : ∑ x : {x : X // ¬ x ∈ achiralSub H hN}, stabPart x.1 (· ∉ H) = 0 :=
    Finset.sum_eq_zero fun x _ => stabPart_out_eq_zero (X := X) H x.2
  change _ = 2 * (∑ x : achiralSub H hN, stabPart x.1 (· ∉ H) +
    ∑ x : {x : X // ¬ x ∈ achiralSub H hN}, stabPart x.1 (· ∉ H))
  rw [h0, add_zero, Finset.mul_sum, numAchiral, mul_comm, orbits_mul_card_eq_sum_stab]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [stab_eq_add H, stabPart_in_eq_out H hH x.2, two_mul]

/-- **Chiral orbits**: `|G| · c + Σ_{g ∉ G⁺} |Fix(g)| = Σ_{g ∈ G⁺} |Fix(g)|`. -/
theorem card_mul_numChiral [DecidablePred (· ∈ H)] :
    Nat.card G * numChiral (X := X) H (Subgroup.normal_of_index_eq_two hH) +
        ∑ g ∈ Finset.univ.filter (· ∉ H), Nat.card {x : X // g • x = x} =
      ∑ g ∈ Finset.univ.filter (· ∈ H), Nat.card {x : X // g • x = x} := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  set hN := Subgroup.normal_of_index_eq_two hH
  rw [sum_fix_filter, sum_fix_filter]
  change Nat.card G * numChiral (X := X) H hN + ∑ y : X, stabPart y (· ∉ H) =
    ∑ y : X, stabPart y (· ∈ H)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : X => x ∈ achiralSub H hN)
      (fun x : X => stabPart x (· ∉ H)),
    ← Fintype.sum_subtype_add_sum_subtype (fun x : X => x ∈ achiralSub H hN)
      (fun x : X => stabPart x (· ∈ H))]
  have h0 : ∑ x : {x : X // ¬ x ∈ achiralSub H hN}, stabPart x.1 (· ∉ H) = 0 :=
    Finset.sum_eq_zero fun x _ => stabPart_out_eq_zero (X := X) H x.2
  have hin : ∑ x : achiralSub (X := X) H hN, stabPart x.1 (· ∈ H) =
      ∑ x : achiralSub (X := X) H hN, stabPart x.1 (· ∉ H) :=
    Finset.sum_congr rfl fun x _ => stabPart_in_eq_out H hH x.2
  have hc : Nat.card G * numChiral (X := X) H hN =
      ∑ x : {x : X // ¬ x ∈ achiralSub H hN}, stabPart x.1 (· ∈ H) := by
    rw [numChiral, mul_comm, @orbits_mul_card_eq_sum_stab _ _ _ _ _ _ (complSub (achiralSub H hN))
      (inferInstance : Fintype {x : X // ¬ x ∈ achiralSub H hN})]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [stab_eq_add H, stabPart_out_eq_zero (X := X) H x.2, add_zero]
  change Nat.card G * numChiral (X := X) H hN +
      (∑ x : achiralSub H hN, stabPart x.1 (· ∉ H) +
        ∑ x : {x : X // ¬ x ∈ achiralSub H hN}, stabPart x.1 (· ∉ H)) =
    ∑ x : achiralSub H hN, stabPart x.1 (· ∈ H) +
      ∑ x : {x : X // ¬ x ∈ achiralSub H hN}, stabPart x.1 (· ∈ H)
  rw [h0, hin, hc, add_zero, add_comm]

/-- **Every orbit is achiral or chiral**: `a + c = |X / G|`. -/
theorem numAchiral_add_numChiral :
    numAchiral (X := X) H (Subgroup.normal_of_index_eq_two hH) +
        numChiral (X := X) H (Subgroup.normal_of_index_eq_two hH) =
      Nat.card (Quotient (orbitRel G X)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  set hN := Subgroup.normal_of_index_eq_two hH
  set f : X → ℕ := fun x => Nat.card {g : G // g • x = x}
  have h1 : numAchiral (X := X) H hN * Nat.card G = ∑ y : achiralSub H hN, f y.1 :=
    orbits_mul_card_eq_sum_stab _
  have h2 : numChiral (X := X) H hN * Nat.card G =
      ∑ y : {x : X // ¬ x ∈ achiralSub H hN}, f y.1 :=
    @orbits_mul_card_eq_sum_stab _ _ _ _ _ _ (complSub (achiralSub H hN))
      (inferInstance : Fintype {x : X // ¬ x ∈ achiralSub H hN})
  have h3 : Nat.card (Quotient (orbitRel G X)) * Nat.card G = ∑ x : X, f x := by
    rw [← burnside_nat, ← Finset.filter_true_of_mem (s := Finset.univ) (p := fun _ : G => True)
      (fun _ _ => trivial), sum_fix_filter]
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun x => Nat.card_congr
      (Equiv.subtypeEquivRight fun g => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)
  have h4 : ∑ x : X, f x = ∑ y : achiralSub H hN, f y.1 +
      ∑ y : {x : X // ¬ x ∈ achiralSub H hN}, f y.1 :=
    (Fintype.sum_subtype_add_sum_subtype (fun x : X => x ∈ achiralSub H hN) f).symm
  have hpos : 0 < Nat.card G := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [add_mul, h1, h2, h3, h4]

end ColumnarGSets.Alphabets
