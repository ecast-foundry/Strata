module

public import Strata.Framework.AdjacencyKinds
public import Strata.Instances.ClosePacked.Stacks
public import Strata.Instances.ClosePacked.Polytypes

/-!
# Close-packed heterostacks: several kinds of layers

Close-packed layers of several kinds `i : ι` (different materials, or
different species of spheres): the geometric rule is the same for all of
them, two adjacent layers never in the same lateral position, and the kinds
are free (ADR-0019, phase 3). The symmetries move positions and layers but
never turn one kind into another. Counted by composition (the coefficient
of `∏ X_i^{s_i}` is the number of inequivalent heterostacks with `s_i`
layers of kind `i`), with `p_j = Σ_i X_i^j`:

- **open stacks** of `n + 1` layers (`cpHetero_open`):
  `4N = 2ⁿ p₁^(n+1) + 0ⁿ p₁^(n+1) + 2^(⌊n/2⌋+1) p₁^((n+1) mod 2) p₂^⌊(n+1)/2⌋`;
- **polytypes** of period `k`, Barlow (`cpPolyHetero_closed`) and polar ZnS
  type (`polarPolyHetero_closed`):
  `12k · N = Σ_{d ∣ k} φ(d) T(d, k/d) p_d^(k/d) + R(k)`,
  `6k · N = Σ_{d ∣ k} φ(d) T(d, k/d) p_d^(k/d)`,
  `T` the rotation term of `Polytypes.lean` and `R(k)` the reflections:
  `2k (2^L − (−1)^L) p₁ p₂^L` for `k = 2L + 1`;
  `L ((4·2^L + 2(−1)^L) p₁² p₂^(L−1) + (2·2^L − 2(−1)^L) p₂^L)` for `k = 2L`.

With one kind (`p_j = X^j`) these are `cp_count`, `cpPoly_closed` and
`polarPoly_closed`. A permutation of the positions only enters through the
count of the stacks it fixes; the kinds only through the cycles of the
layers.

## References

- [ADR-0019](../../../docs/adr/0019-adjacency-constraints-transfer-matrices.md), phase 3.
-/

@[expose] public section

namespace Strata.Instances.ClosePacked

open Strata Strata.Framework DihedralGroup
open Strata.Framework.ColumnarSpec

variable (ι : Type) [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma three_ne : (3 : MvPolynomial ι ℤ) ≠ 0 := fun h => by
  rw [show (3 : MvPolynomial ι ℤ) = MvPolynomial.C 3 by simp, MvPolynomial.C_eq_zero] at h
  norm_num at h

/-! ## Open stacks -/

/-- Close-packed heterostacks of `n` layers, by composition. -/
noncomputable abbrev cpHetero (n : ℕ) : MvPolynomial ι ℤ :=
  heteroGen ι (cpSpec.toSpec.toSpec.layerAct n) (cpChains n) ℤ

/-- **Close-packed heterostacks, every length**. -/
theorem cpHetero_open (n : ℕ) :
    4 * cpHetero ι (n + 1) =
      2 ^ n * pKind ι ℤ 1 ^ (n + 1) + 0 ^ n * pKind ι ℤ 1 ^ (n + 1) +
        2 ^ (n / 2 + 1) * pKind ι ℤ 1 ^ ((n + 1) % 2) * pKind ι ℤ 2 ^ ((n + 1) / 2) := by
  have h := hetero_adj_poly positions (ColumnarSpec.isAdjInvariant_ne _) cpSpec.isFlip ι ℤ
    (n + 1)
  rw [Finset.sum_congr rfl fun g _ => by
    rw [RowSystem.card_fixed_ne positions _ cpSpec.isFlip (fun _ _ => Iff.rfl) n g]] at h
  have hG : (Fintype.card cpSpec.G : MvPolynomial ι ℤ) = 3 * 4 := by
    rw [← Nat.card_eq_fintype_card, cpSpec.card_G, card_P]
    norm_num
  have h2 : (∑ g : cpSpec.G, ((RowSystem.neTerm n (decide (g.2 = 1))
        (Nat.card {w : positions // g • w = w}) (Nat.card {w : positions // (g * g) • w = w}) :
          ℕ) : MvPolynomial ι ℤ) * openKind ι ℤ (n + 1) (decide (g.2 = 1))) =
      (((Finset.univ : Finset cpSpec.G).val.map (profile cpSpec.eps positions)).map
        fun x => ((RowSystem.neTerm n x.1 x.2.1 x.2.2 : ℕ) : MvPolynomial ι ℤ) *
          openKind ι ℤ (n + 1) x.1).sum := by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun g _ => ?_
    simp only [Function.comp_apply, profile, natCard_fixRows]
    rfl
  rw [hG] at h
  replace h := h.trans h2
  rw [cp_profile] at h
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton, RowSystem.neTerm, openKind, ↓reduceIte,
    Bool.false_eq_true] at h
  have key : (3 : MvPolynomial ι ℤ) * (4 * cpHetero ι (n + 1)) =
      3 * (2 ^ n * pKind ι ℤ 1 ^ (n + 1) + 0 ^ n * pKind ι ℤ 1 ^ (n + 1) +
        2 ^ (n / 2 + 1) * pKind ι ℤ 1 ^ ((n + 1) % 2) * pKind ι ℤ 2 ^ ((n + 1) / 2)) := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · simp only [show 2 * m % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega,
        show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, zero_ne_one,
        ↓reduceIte] at h ⊢
      push_cast at h
      norm_num at h
      linear_combination h
    · simp only [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1 + 1) % 2 = 0 by omega,
        show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        ↓reduceIte] at h ⊢
      push_cast at h
      norm_num at h
      linear_combination h
  exact mul_left_cancel₀ (three_ne ι) key

/-! ## Periodic stacks: polytypes -/

section Periodic

variable {k : ℕ} {Γ : Type} [Group Γ] (ρ₀ : Γ →* DihedralGroup k)

/-- Close-packed heteropolytypes under `Γ × S₃`, by composition. -/
noncomputable abbrev genPolyHetero [NeZero k] : MvPolynomial ι ℤ :=
  heteroGen ι ((dihAct k).comp (genρ ρ₀)) (genPeriodic ρ₀) ℤ

/-- Burnside for heteropolytypes, summed over `S₃` first. -/
theorem genPolyHetero_sum [Fintype Γ] [NeZero k] :
    (Fintype.card (Γ × Equiv.Perm (Fin 3)) : MvPolynomial ι ℤ) * genPolyHetero ι ρ₀ =
      ∑ h : Γ, ((∑ π : Equiv.Perm (Fin 3), cpTerm k (ρ₀ h) π : ℤ) : MvPolynomial ι ℤ) *
        perKind ι ℤ (ρ₀ h) := by
  rw [hetero_periodic_poly (genρ ρ₀) _ (ne_adj ρ₀) ι ℤ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hc := card_fixed_periodic_ne (Y := CPos) (ρ := genρ ρ₀) _ (ne_adj ρ₀)
    (fun _ _ => Iff.rfl) (h, π)
  rw [term_eq] at hc
  rw [← hc, Int.cast_natCast]
  rfl

/-- A sum over `ℤ/k` of a function of the order, grouped by the order. -/
lemma sum_addOrderOf_smul (k : ℕ) [NeZero k] {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ a : ZMod k, F (addOrderOf a) = ∑ d ∈ k.divisors, Nat.totient d • F d := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := addOrderOf) (t := k.divisors)
    (fun a _ => Nat.mem_divisors.2 ⟨by simpa [ZMod.card] using addOrderOf_dvd_card (x := a),
      NeZero.ne k⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const]
  congr 1
  have := IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod k) (d := d)
    (by simpa [ZMod.card] using Nat.dvd_of_mem_divisors hd)
  simpa using this

/-- A sum over `ℤ/k` as a sum over `0, …, k − 1`. -/
lemma sum_zmod_val' (k : ℕ) [NeZero k] {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ s : ZMod k, F s.val = ∑ i ∈ Finset.range k, F i := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos k)).symm⟩
  exact Fin.sum_univ_eq_sum_range (fun i => F i) (n + 1)

lemma sum_range_parity' {M : Type*} [AddCommMonoid M] (L : ℕ) (a b : M) :
    ∑ i ∈ Finset.range (2 * L), (if i % 2 = 0 then a else b) = L • (a + b) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [show 2 * L % 2 = 0 by omega, show (2 * L + 1) % 2 = 1 by omega,
      show ¬ ((1 : ℕ) = 0) by decide, ↓reduceIte, succ_nsmul, add_assoc]

/-- All of `S₃` on a reflection, odd period `2L + 1`. -/
lemma reflAll_odd (L i : ℕ) :
    reflNe (2 * L + 1) i 3 3 + 3 * reflNe (2 * L + 1) i 1 3 + 2 * reflNe (2 * L + 1) i 0 0 =
      2 * (2 ^ L - (-1) ^ L) := by
  unfold reflNe
  simp only [show (2 * L + 1) % 2 = 1 by omega, show (2 * L + 1) / 2 = L by omega, ↓reduceIte]
  linear_combination 2 * mul_gW (3 : ℤ) L

/-- All of `S₃` on a reflection, even period `2L`: axis through two layers
(`i` even) or two gaps (`i` odd). -/
lemma reflAll_even (L i : ℕ) (hL : 0 < L) :
    reflNe (2 * L) i 3 3 + 3 * reflNe (2 * L) i 1 3 + 2 * reflNe (2 * L) i 0 0 =
      if i % 2 = 0 then 4 * 2 ^ L + 2 * (-1) ^ L else 2 * 2 ^ L - 2 * (-1) ^ L := by
  unfold reflNe
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  simp only [show 2 * (M + 1) % 2 = 0 by omega, show 2 * (M + 1) / 2 = M + 1 by omega,
    show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte, Nat.add_sub_cancel]
  have h1 := mul_gW (3 : ℤ) (M + 1)
  have h0 := mul_gW (3 : ℤ) M
  split_ifs
  · linear_combination 4 * h1
  · rw [pow_succ, pow_succ]
    linear_combination 4 * h0

/-- The reflections, all of `S₃`, with the kinds. -/
noncomputable def heteroRefl (k : ℕ) : MvPolynomial ι ℤ :=
  if k % 2 = 1 then
    (k : MvPolynomial ι ℤ) * (2 * (2 ^ (k / 2) - (-1) ^ (k / 2))) * pKind ι ℤ 1 *
      pKind ι ℤ 2 ^ (k / 2)
  else ((k / 2 : ℕ) : MvPolynomial ι ℤ) *
    ((4 * 2 ^ (k / 2) + 2 * (-1) ^ (k / 2)) * pKind ι ℤ 1 ^ 2 * pKind ι ℤ 2 ^ (k / 2 - 1) +
      (2 * 2 ^ (k / 2) - 2 * (-1) ^ (k / 2)) * pKind ι ℤ 2 ^ (k / 2))

/-- The rotations, all of `S₃`, with the kinds. -/
noncomputable def heteroRot (k : ℕ) : MvPolynomial ι ℤ :=
  ∑ d ∈ k.divisors, (Nat.totient d : MvPolynomial ι ℤ) * (polyRot d (k / d) : MvPolynomial ι ℤ) *
    pKind ι ℤ d ^ (k / d)

omit [DecidableEq ι] in
lemma sum_rot_hetero (k : ℕ) [NeZero k] :
    ∑ s : ZMod k, ((∑ π : Equiv.Perm (Fin 3), cpTerm k (r s) π : ℤ) : MvPolynomial ι ℤ) *
      perKind ι ℤ (r s) = heteroRot ι k := by
  have hF : ∀ s : ZMod k, ((∑ π : Equiv.Perm (Fin 3), cpTerm k (r s) π : ℤ) :
      MvPolynomial ι ℤ) * perKind ι ℤ (r s) =
      (fun d => (polyRot d (k / d) : MvPolynomial ι ℤ) * pKind ι ℤ d ^ (k / d))
        (addOrderOf s) := fun s => by
    have ho : addOrderOf s = k / Nat.gcd s.val k := by
      conv_lhs => rw [← ZMod.natCast_zmod_val s]
      rw [ZMod.addOrderOf_coe _ (NeZero.ne k), Nat.gcd_comm]
    rw [sum_rot_perm k s (Nat.gcd_pos_of_pos_right _ (NeZero.pos k))]
    simp only [perKind]
    rw [ho, Nat.div_div_self (Nat.gcd_dvd_right _ _) (NeZero.ne k)]
  rw [Finset.sum_congr rfl fun s _ => hF s,
    sum_addOrderOf_smul k (fun d => (polyRot d (k / d) : MvPolynomial ι ℤ) * pKind ι ℤ d ^ (k / d)),
    heteroRot]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [nsmul_eq_mul, mul_assoc]

omit [DecidableEq ι] in
lemma sum_refl_hetero (k : ℕ) [NeZero k] :
    ∑ s : ZMod k, ((∑ π : Equiv.Perm (Fin 3), cpTerm k (sr s) π : ℤ) : MvPolynomial ι ℤ) *
      perKind ι ℤ (sr s) = heteroRefl ι k := by
  simp only [sum_refl_perm, perKind]
  rw [sum_zmod_val' k (fun i => ((reflNe k i 3 3 + 3 * reflNe k i 1 3 + 2 * reflNe k i 0 0 : ℤ) :
      MvPolynomial ι ℤ) * (pKind ι ℤ 1 ^ reflFix k i * pKind ι ℤ 2 ^ ((k - reflFix k i) / 2)))]
  unfold heteroRefl reflFix
  rcases Nat.even_or_odd' k with ⟨L, rfl | rfl⟩
  · have hL : 0 < L := by have := NeZero.pos (2 * L); omega
    simp only [show ¬ (2 * L % 2 = 1) by omega, ↓reduceIte, show 2 * L / 2 = L by omega]
    rw [Finset.sum_congr rfl (g := fun i => if i % 2 = 0 then
        ((4 * 2 ^ L + 2 * (-1) ^ L : ℤ) : MvPolynomial ι ℤ) * (pKind ι ℤ 1 ^ 2 *
          pKind ι ℤ 2 ^ (L - 1)) else
        ((2 * 2 ^ L - 2 * (-1) ^ L : ℤ) : MvPolynomial ι ℤ) * (pKind ι ℤ 1 ^ 0 *
          pKind ι ℤ 2 ^ L)) fun i _ => by
        rw [reflAll_even L i hL]
        split_ifs <;> congr 3 <;> omega,
      sum_range_parity', nsmul_eq_mul]
    push_cast
    ring
  · simp only [show (2 * L + 1) % 2 = 1 by omega, ↓reduceIte, show (2 * L + 1) / 2 = L by omega,
      reflAll_odd, show 2 * L + 1 - 1 = 2 * L by omega, show 2 * L / 2 = L by omega,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

omit [Fintype ι] [DecidableEq ι] in
lemma card_polarG' (k : ℕ) [NeZero k] :
    (Fintype.card (PolarG k) : MvPolynomial ι ℤ) = 6 * k := by
  rw [← Nat.card_eq_fintype_card, card_polarG]
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma card_polyG' (k : ℕ) [NeZero k] :
    (Fintype.card (PolyG k) : MvPolynomial ι ℤ) = 12 * k := by
  rw [← Nat.card_eq_fintype_card, card_polyG]
  push_cast
  ring

/-- **Close-packed heteropolytypes (Barlow), every period `k`**:
`12k · N = Σ_{d ∣ k} φ(d) T(d, k/d) p_d^(k/d) + R(k)`. -/
theorem cpPolyHetero_closed (k : ℕ) [NeZero k] :
    (12 * k : MvPolynomial ι ℤ) * genPolyHetero ι (MonoidHom.id (DihedralGroup k)) =
      heteroRot ι k + heteroRefl ι k := by
  rw [← card_polyG' ι k, genPolyHetero_sum, ← sum_rot_hetero ι k, ← sum_refl_hetero ι k,
    ← Equiv.sum_comp DihedralGroup.equivSum.symm, Fintype.sum_sum_type]
  rfl

/-- **Polar close-packed heteropolytypes (ZnS type), every period `k`**:
`6k · N = Σ_{d ∣ k} φ(d) T(d, k/d) p_d^(k/d)`. -/
theorem polarPolyHetero_closed (k : ℕ) [NeZero k] :
    (6 * k : MvPolynomial ι ℤ) * genPolyHetero ι (dihRot k) = heteroRot ι k := by
  rw [← card_polarG' ι k, genPolyHetero_sum, ← sum_rot_hetero ι k]
  exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ => rfl

end Periodic

end Strata.Instances.ClosePacked
