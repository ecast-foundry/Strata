module

public import Strata.Framework.PolyaWeight
public import Strata.Framework.Adjacency
public import Strata.Framework.AdjacencyPeriodic

/-!
# Several kinds of layers on constrained stacks

A **heterostack** is a stack together with a kind `i : ι` for every layer
(ADR-0019, phase 3). Here the constraint between adjacent layers is
geometric (on the stack, for instance on the lateral positions) and the
kinds decorate the layers freely: the group moves the layers, and with them
the kinds, but never turns one kind into another. The heterostacks are the
product `X × (D → ι)` of the constrained stacks `X` and the kind words on
the layers `D`, with the diagonal action (`HeteroChain`).

Counted by composition (the monomial `∏ X_i^{s_i}` of a heterostack with
`s_i` layers of kind `i`, `heteroGen`), Burnside with weights factorises:

  `|G| · P = Σ_g |Fix_X(g)| · ∏_{cycles O of g on the layers} p_{|O|}`

(`hetero_poly`), with `p_j = Σ_i X_i^j` the power sums of the kinds. The
first factor is the count of constrained stacks fixed by `g`, already
known (`card_fixed_ne`, `card_fixed_rot_ne`, `card_fixed_refl_ne`); the
second depends only on how `g` permutes the layers:

- open stacks of `n` layers (`hetero_adj_poly`): `p₁ⁿ` if `g` keeps the
  layers, `p₁^(n mod 2) p₂^⌊n/2⌋` if it reverses them;
- periodic stacks of period `k` (`hetero_periodic_poly`): `p_d^(k/d)` for
  a rotation of order `d`, `p₁^f p₂^((k−f)/2)` for a reflection with `f`
  fixed positions (`f = 1` for odd `k`; `2` or `0` for even `k`, by the
  parity of the axis: `card_refl_fixed`).

The coefficient of `∏ X_i^{s_i}` is the number of inequivalent
heterostacks with that composition (`coeff_heteroGen`).

## References

- [ADR-0019](../../docs/adr/0019-adjacency-constraints-transfer-matrices.md), phase 3.
-/

@[expose] public section

namespace Strata.Framework

open MulAction Function DihedralGroup

/-! ## Heterostacks -/

section Hetero

variable {G : Type} [Group G] {D : Type} (ι : Type) (σ : G →* Equiv.Perm D)

/-- The kind words on the layers: the group moves the layers, not the
kinds. -/
abbrev kindWords : PowerSpec where
  G := G
  D := D
  C := ι
  dom := σ
  col := 1

instance : MulAction G (kindWords ι σ).Fun := PowerSpec.instMulActionFun (kindWords ι σ)

instance [Finite D] [Finite ι] : Finite (kindWords ι σ).Fun := inferInstanceAs (Finite (D → ι))

variable (X : Type) [MulAction G X]

/-- **Heterostacks**: a stack and a kind for every layer, the group acting on
both. -/
abbrev HeteroChain : Type := X × (kindWords ι σ).Fun

variable (R : Type) [CommSemiring R] {ι σ}

lemma kind_inv : PowerSpec.IsWInvariant (P := kindWords ι σ)
    (fun c : ι => (MvPolynomial.X c : MvPolynomial ι R)) := fun _ _ => rfl

variable (ι σ)

/-- The monomial of the composition of a kind word. -/
noncomputable def kWeight [Fintype D] (f : (kindWords ι σ).Fun) : MvPolynomial ι R :=
  ∏ d, MvPolynomial.X ((f : D → ι) d)

/-- The monomial of the composition of a heterostack, on the orbits. -/
noncomputable def heteroW [Fintype D] : Quotient (orbitRel G (HeteroChain ι σ X)) → MvPolynomial ι R :=
  Quotient.lift (fun x => kWeight ι σ R x.2)
    fun a b h => by
      obtain ⟨g, rfl⟩ := h
      let _ : Fintype (kindWords ι σ).D := inferInstanceAs (Fintype D)
      exact PowerSpec.weight_smul (kind_inv R) g b.2

noncomputable instance [Finite X] [Finite D] [Finite ι] :
    Fintype (Quotient (orbitRel G (HeteroChain ι σ X))) := Fintype.ofFinite _

/-- The generating polynomial of the heterostacks by composition. -/
noncomputable def heteroGen [Finite X] [Fintype D] [Finite ι] : MvPolynomial ι R :=
  ∑ Ω, heteroW ι σ X R Ω

/-- The power sum `p_j = Σ_i X_i^j` of the kinds. -/
noncomputable def pKind [Fintype ι] (j : ℕ) : MvPolynomial ι R := ∑ i, MvPolynomial.X i ^ j

/-- **Burnside for heterostacks**: the stacks fixed by `g` times the kind
words fixed by `g`, a product over the cycles of `g` on the layers. -/
theorem hetero_poly [Fintype G] [Finite X] [Fintype D] [DecidableEq D] [Fintype ι]
    [DecidableEq ι] :
    (Fintype.card G : MvPolynomial ι R) * heteroGen ι σ X R =
      ∑ g : G, (Nat.card {x : X // g • x = x} : MvPolynomial ι R) *
        ∏ O : Cycles (σ g), pKind ι R (minimalPeriod (σ g) (cycleRep (σ g) O)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype (kindWords ι σ).D := inferInstanceAs (Fintype D)
  let _ : DecidableEq (kindWords ι σ).D := inferInstanceAs (DecidableEq D)
  let _ : Fintype (kindWords ι σ).C := inferInstanceAs (Fintype ι)
  let _ : DecidableEq (kindWords ι σ).C := inferInstanceAs (DecidableEq ι)
  let _ : Fintype (kindWords ι σ).Fun := inferInstanceAs (Fintype (D → ι))
  rw [← nsmul_eq_mul, heteroGen, ← sum_fixed_weight (heteroW ι σ X R)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hf : (Finset.univ.filter fun p : HeteroChain ι σ X => g • p = p) =
      (Finset.univ.filter fun x : X => g • x = x) ×ˢ
        (Finset.univ.filter fun f : (kindWords ι σ).Fun => g • f = f) := by
    ext ⟨x, f⟩
    simp [Prod.ext_iff]
  rw [hf, Finset.sum_product]
  have hin : ∀ x : X, ∑ f ∈ Finset.univ.filter (fun f : (kindWords ι σ).Fun => g • f = f),
      heteroW ι σ X R (Quotient.mk _ (x, f)) =
        ∏ O : Cycles (σ g), pKind ι R (minimalPeriod (σ g) (cycleRep (σ g) O)) := fun x => by
    refine Eq.trans ?_ ((PowerSpec.sum_fixed_weight_pow (P := kindWords ι σ) (kind_inv R) g).trans ?_)
    · rfl
    refine Finset.prod_congr rfl fun O _ => ?_
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun c => rfl) _ _ fun _ => rfl
  rw [Finset.sum_congr rfl fun x _ => hin x, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The coefficient of the monomial `s` is the number of inequivalent
heterostacks with composition `s`. -/
theorem coeff_heteroGen [Finite X] [Fintype D] [Finite ι] (s : ι →₀ ℕ) :
    (heteroGen ι σ X ℕ).coeff s =
      Nat.card {Ω : Quotient (orbitRel G (HeteroChain ι σ X)) //
        heteroW ι σ X ℕ Ω = MvPolynomial.monomial s 1} := by
  classical
  rw [heteroGen, MvPolynomial.coeff_sum, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun Ω _ => ?_
  induction Ω using Quotient.inductionOn with
  | h x =>
    let _ : Fintype (kindWords ι σ).D := inferInstanceAs (Fintype D)
    change (PowerSpec.weight (fun c : ι => (MvPolynomial.X c : MvPolynomial ι ℕ)) x.2).coeff s =
      if PowerSpec.weight (fun c : ι => (MvPolynomial.X c : MvPolynomial ι ℕ)) x.2 =
        MvPolynomial.monomial s 1 then 1 else 0
    have hw := PowerSpec.weight_kind (P := kindWords ι σ) (κ := id) x.2
    simp only [id] at hw
    rw [hw, MvPolynomial.coeff_monomial]
    by_cases h : PowerSpec.contentK id x.2 = s
    · simp [h]
    · have h' : MvPolynomial.monomial (PowerSpec.contentK id x.2) (1 : ℕ) ≠
          MvPolynomial.monomial s 1 :=
        fun e => h ((MvPolynomial.monomial_left_injective one_ne_zero) e)
      simp [h, h']

end Hetero

/-! ## Open stacks -/

section Open

variable {S : ColumnarSpec} {ε : S.G →* Multiplicative (ZMod 2)} (R : RowSystem S)
  {A : S.Row → S.Row → Prop} (hA : ColumnarSpec.IsAdjInvariant ε A) (hε : S.IsFlip ε)
  (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [CommSemiring K]

/-- The factor of the kinds for open stacks of `n` layers. -/
noncomputable def openKind (n : ℕ) (keep : Bool) : MvPolynomial ι K :=
  if keep then pKind ι K 1 ^ n else pKind ι K 1 ^ (n % 2) * pKind ι K 2 ^ (n / 2)

/-- **Open heterostacks**: `|G| · P_n = Σ_g |Fix(g)| · openKind n g`. -/
theorem hetero_adj_poly [Fintype S.G] [Fintype S.A] [DecidableEq S.A] (n : ℕ) :
    (Fintype.card S.G : MvPolynomial ι K) *
        heteroGen ι (S.layerAct n) (R.chainsAdj A hA hε n) K =
      ∑ g : S.G, (Nat.card {c : S.Chain n // c ∈ R.chainsAdj A hA hε n ∧ g • c = c} :
        MvPolynomial ι K) * openKind ι K n (decide (ε g = 1)) := by
  rw [hetero_poly]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  · congr 1
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
        invFun := fun c => ⟨⟨c.1, c.2.1⟩, Subtype.ext c.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · unfold openKind
    by_cases h : ε g = 1
    · simp only [h, decide_true, ↓reduceIte]
      have key : ∀ τ : Equiv.Perm (Fin n), τ = 1 →
          ∏ O : Cycles τ, pKind ι K (minimalPeriod τ (cycleRep τ O)) = pKind ι K 1 ^ n := by
        rintro τ rfl
        exact prod_cycles_one n _
      exact key _ (hε.layerAct_of_eq_one h)
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have key : ∀ τ : Equiv.Perm (Fin n), τ = Fin.revPerm →
          ∏ O : Cycles τ, pKind ι K (minimalPeriod τ (cycleRep τ O)) =
            pKind ι K 1 ^ (n % 2) * pKind ι K 2 ^ (n / 2) := by
        rintro τ rfl
        exact prod_cycles_rev n _
      exact key _ (hε.layerAct_of_ne_one h)

end Open

/-! ## Periodic stacks -/

section Periodic

/-- **Every cycle of a rotation has length the order of the rotation.** -/
lemma minimalPeriod_addRight {B : Type*} [AddCommGroup B] (i x : B) :
    minimalPeriod (· + i) x = addOrderOf i := by
  rw [show addOrderOf i = minimalPeriod (i + ·) 0 from rfl, minimalPeriod_eq_minimalPeriod_iff]
  intro m
  simp only [IsPeriodicPt, IsFixedPt, add_right_iterate_apply, add_left_iterate_apply, add_zero,
    add_eq_left]

/-- The positions fixed by a reflection of `D_k`. -/
def reflFix (k s : ℕ) : ℕ := if k % 2 = 1 then 1 else if s % 2 = 0 then 2 else 0

lemma dvd_lt_three {k v : ℕ} (h : k ∣ v) (hv : v < 3 * k) : v = 0 ∨ v = k ∨ v = 2 * k := by
  obtain ⟨c, rfl⟩ := h
  have hc : c < 3 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; omega
    · exact (Nat.mul_lt_mul_left hk).1 (by linarith)
  interval_cases c <;> simp [mul_comm]

/-- **The fixed positions of a reflection** `x ↦ -x - s`: one for odd `k`;
for even `k`, two if the axis `s` is even (through two layers), none if it
is odd (through two gaps). -/
theorem card_refl_fixed (k : ℕ) [NeZero k] (s : ZMod k) :
    Nat.card {x : ZMod k // -x - s = x} = reflFix k s.val := by
  classical
  have hk := NeZero.pos k
  have hs := s.val_lt
  set v := s.val with hv
  let T := (Finset.range k).filter fun i => k ∣ 2 * i + v
  have hcond : ∀ x : ZMod k, -x - s = x ↔ k ∣ 2 * x.val + v := fun x => by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, hv, ZMod.natCast_zmod_val]
    constructor <;> intro h <;> linear_combination -h
  have e : {x : ZMod k // -x - s = x} ≃ {i : ℕ // i ∈ T} :=
    { toFun := fun x => ⟨x.1.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 x.1.val_lt,
        (hcond x.1).1 x.2⟩⟩
      invFun := fun i => ⟨(i.1 : ZMod k), by
        have hi := Finset.mem_filter.1 i.2
        rw [hcond, ZMod.val_cast_of_lt (Finset.mem_range.1 hi.1)]
        exact hi.2⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Subtype.ext (ZMod.val_cast_of_lt
        (Finset.mem_range.1 (Finset.mem_filter.1 i.2).1)) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hmem : ∀ i, i ∈ T ↔ i < k ∧ (2 * i + v = 0 ∨ 2 * i + v = k ∨ 2 * i + v = 2 * k) :=
    fun i => by
      simp only [T, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hd⟩
        exact ⟨hi, dvd_lt_three hd (by omega)⟩
      · rintro ⟨hi, h | h | h⟩ <;> refine ⟨hi, ?_⟩ <;> rw [h] <;> simp
  unfold reflFix
  rcases Nat.even_or_odd' k with ⟨L, hL | hL⟩
  · simp only [show ¬ k % 2 = 1 by omega, ↓reduceIte]
    rcases Nat.even_or_odd' v with ⟨u, hu | hu⟩
    · simp only [show v % 2 = 0 by omega, ↓reduceIte]
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · have hT : T = {0, L} := by
          ext i
          simp only [hmem, Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hT, Finset.card_pair (by omega)]
      · have hT : T = {L - u, 2 * L - u} := by
          ext i
          simp only [hmem, Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hT, Finset.card_pair (by omega)]
    · simp only [show ¬ v % 2 = 0 by omega, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [hmem] at hi
      omega
  · simp only [show k % 2 = 1 by omega, ↓reduceIte]
    rcases Nat.even_or_odd' v with ⟨u, hu | hu⟩
    · rcases Nat.eq_zero_or_pos u with h0 | h0
      · exact Finset.card_eq_one.2 ⟨0, by ext i; simp only [hmem, Finset.mem_singleton]; omega⟩
      · exact Finset.card_eq_one.2 ⟨k - u, by ext i; simp only [hmem, Finset.mem_singleton]; omega⟩
    · exact Finset.card_eq_one.2 ⟨L - u, by ext i; simp only [hmem, Finset.mem_singleton]; omega⟩

variable {G : Type} [Group G] {Y : Type} [MulAction G Y] {k : ℕ} (ρ : G →* DihedralGroup k)
  (A : Y → Y → Prop) (hA : IsAdjInvariantP ρ A) (ι : Type) [Fintype ι] [DecidableEq ι]
  (K : Type) [CommSemiring K]

instance [Finite Y] [NeZero k] : Finite (PeriodicChain Y ρ) := inferInstanceAs (Finite (ZMod k → Y))

/-- The factor of the kinds for periodic stacks: `p_d^(k/d)` for a rotation
of order `d`, `p₁^f p₂^((k−f)/2)` for a reflection with `f` fixed
positions. -/
noncomputable def perKind : DihedralGroup k → MvPolynomial ι K
  | r s => pKind ι K (addOrderOf s) ^ (k / addOrderOf s)
  | sr s => pKind ι K 1 ^ reflFix k s.val * pKind ι K 2 ^ ((k - reflFix k s.val) / 2)

/-- **Periodic heterostacks (polytypes with several kinds of layers)**:
`|G| · P = Σ_g |Fix(g)| · perKind (ρ g)`. -/
theorem hetero_periodic_poly [Fintype G] [Finite Y] [NeZero k] :
    (Fintype.card G : MvPolynomial ι K) *
        heteroGen ι ((dihAct k).comp ρ) (chainsP ρ A hA) K =
      ∑ g : G, (Nat.card {c : PeriodicChain Y ρ // c ∈ chainsP ρ A hA ∧ g • c = c} :
        MvPolynomial ι K) * perKind ι K (ρ g) := by
  rw [hetero_poly]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  · congr 1
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
        invFun := fun c => ⟨⟨c.1, c.2.1⟩, Subtype.ext c.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · show ∏ O : Cycles (dihAct k (ρ g)),
        pKind ι K (minimalPeriod (dihAct k (ρ g)) (cycleRep (dihAct k (ρ g)) O)) =
          perKind ι K (ρ g)
    generalize ρ g = d
    cases d with
    | r s =>
      have key : ∀ τ : Equiv.Perm (ZMod k), ⇑τ = (· + s) →
          ∏ O : Cycles τ, pKind ι K (minimalPeriod τ (cycleRep τ O)) =
            pKind ι K (addOrderOf s) ^ (k / addOrderOf s) := by
        intro τ hτ
        rw [prod_cycles_of_period_eq τ (L := addOrderOf s) (fun x => by
          rw [hτ]; exact minimalPeriod_addRight s x), Nat.card_eq_fintype_card, ZMod.card]
      exact key _ rfl
    | sr s =>
      have hinv : dihAct k (sr s) * dihAct k (sr s) = 1 := by
        rw [← map_mul, sr_mul_sr, sub_self, ← one_def, map_one]
      rw [prod_cycles_involution _ hinv, Nat.card_eq_fintype_card (α := ZMod k), ZMod.card]
      have hf : Nat.card {x // dihAct k (sr s) x = x} = reflFix k s.val :=
        (Nat.card_congr (Equiv.subtypeEquivRight fun x => Iff.rfl)).trans (card_refl_fixed k s)
      rw [hf]
      rfl

end Periodic

end Strata.Framework
