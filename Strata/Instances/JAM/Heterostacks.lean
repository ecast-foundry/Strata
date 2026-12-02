module

public import Strata.Framework.PolyaContent
public import Strata.Instances.JAM.Extended
public import Strata.Instances.JAM.Dichotomy

/-!
# Heterostacks: two kinds of JAM layers, counted by composition

Stacks that mix two kinds of layers on the buckled JAM spec over three
species, each kind the orbit of one base row, no symmetry turning one kind
into the other. Every stack is counted by its number of layers of the
**marked** kind (ADR-0018, phase 2).

By Pólya's theorem with content (`PowerSpec.content_poly`) on the rows view
(`RowSystem.toPower`), `12 · P_n(X) = Σ_g hterm n (tprofile g)` for every
`n` (`twelve_mul_twoGen`): the twelve group elements enter through a
two-kind profile (`tprofile`: whether `g` keeps the layers, and the marked
and unmarked rows fixed by `g` and by `g²`), which the kernel computes on the
group. The coefficient of `X^m` in `P_n` is the number of inequivalent
`n`-layer stacks with `m` marked layers (`coeff_twoGen`).

Two instances:

- **1H / Janus 1H** (`[+0, *0, (+1−1)]`, MoS₂-type; `[+0, *0, (+1−2)]`,
  MoSSe-type), marked: Janus.
  `12 · P_n = (12X + 6)ⁿ + c_n (12X² + 6)^⌊n/2⌋`, `c_n = 4` (even), `6` (odd).
  `P₂ = 16X² + 12X + 5`, `P₃ = 144X³ + 222X² + 108X + 21`; the extremes are
  the BPL counts (no Janus layer) and the BBU counts (all Janus).
- **MoS₂ / WS₂** (`[+0, *0, (+2−2)]`, `[+0, *1, (+2−2)]`: two metals, one
  chalcogen), marked: WS₂.
  `12 · P_n = (6X + 6)ⁿ + c_n (6X² + 6)^⌊n/2⌋`, `c_n = 4` (even), `6X + 6` (odd).
  `P₂ = 5X² + 6X + 5`, `P₃ = 21X³ + 57X² + 57X + 21`; palindromic (exchanging
  the metals), with the BPL counts at both ends.

## Main results

- `twelve_mul_twoGen`, `coeff_twoGen`: the general two-kind formula.
- **`heteroPoly`**, `heteroPoly_two`, `heteroPoly_three`, **`hetero_no_janus`**.
- **`tmdPoly`**, `tmdPoly_two`, `tmdPoly_three`, **`tmd_no_w`**.

## References

- [ADR-0018](../../../docs/adr/0018-polya-de-bruijn-bridge.md).
-/

@[expose] public section

namespace Strata.Instances.JAM

open Strata Strata.Framework Polynomial MulAction Function

/-! ## Two kinds of layers -/

/-- The row type of the buckled JAM spec over three species. -/
abbrev Row3 : Type := (jamSpec (Fin 3) .buckled).Row

/-- The rows of one kind: the orbit of a base row. -/
abbrev rowsOf (b : Row3) : RowSystem (jamSpec (Fin 3) .buckled) :=
  RowSystem.generated (({b} : Finset Row3) : Set _)

/-- The rows of the stacks: both kinds. -/
abbrev twoRows (bN bT : Row3) : RowSystem (jamSpec (Fin 3) .buckled) :=
  RowSystem.generated (({bN, bT} : Finset Row3) : Set _)

section TwoKinds

variable (bN bT : Row3)

lemma mem_twoRows (w : Row3) : w ∈ twoRows bN bT ↔ w ∈ rowsOf bN ∨ w ∈ rowsOf bT := by
  rw [mem_generated_single, mem_generated_single, RowSystem.mem_generated]
  constructor
  · rintro ⟨b, hb, g, rfl⟩
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hb
    · exact Or.inl ⟨g, rfl⟩
    · rw [Finset.mem_singleton.1 hb]
      exact Or.inr ⟨g, rfl⟩
  · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact ⟨bN, Finset.mem_coe.2 (Finset.mem_insert_self _ _), g, rfl⟩
    · exact ⟨bT, Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        g, rfl⟩

variable {bN bT}

lemma not_mem_of_ne (hne : ∀ x : Gs (Fin 3) .buckled, x • bN ≠ bT) {w : Row3}
    (hw : w ∈ rowsOf bN) : w ∉ rowsOf bT := by
  rw [mem_generated_single] at hw
  rw [mem_generated_single]
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hw
  apply hne (y⁻¹ * x)
  rw [mul_smul, ← hy, inv_smul_smul]

variable (bN bT) (n : ℕ)

/-- The two-kind stacks of `n` layers as colourings of the layers by rows. -/
abbrev twoP : PowerSpec := (twoRows bN bT).toPower n

/-- The marked colours: the rows of the kind `bT`. -/
def markT : Set (twoP bN bT n).C := {c | (show twoRows bN bT from c).1 ∈ rowsOf bT}

instance : DecidablePred (· ∈ markT bN bT n) := fun c =>
  inferInstanceAs (Decidable ((show twoRows bN bT from c).1 ∈ rowsOf bT))

lemma markT_invariant : PowerSpec.IsInvariant (markT bN bT n) := fun g c =>
  SubMulAction.smul_mem_iff' (rowsOf bT) (show Gs (Fin 3) .buckled from g)
    (x := (show twoRows bN bT from c).1)

instance : Fintype (twoP bN bT n).G := inferInstanceAs (Fintype (Gs (Fin 3) .buckled))
instance : Fintype (twoP bN bT n).D := inferInstanceAs (Fintype (Fin n))
instance : DecidableEq (twoP bN bT n).D := inferInstanceAs (DecidableEq (Fin n))
instance : Fintype (twoP bN bT n).C := inferInstanceAs (Fintype (twoRows bN bT))
instance : DecidableEq (twoP bN bT n).C := inferInstanceAs (DecidableEq (twoRows bN bT))

lemma markedFix_eq (h : Gs (Fin 3) .buckled) :
    PowerSpec.markedFix (markT bN bT n) h = orbitFix bT h := by
  rw [← fixRows_eq_orbitFix (rowsOf bT) bT (mem_generated_single _) h, ← natCard_fixRows]
  exact Nat.card_congr
    { toFun := fun c => ⟨⟨c.1.1, c.2.2⟩,
        Subtype.ext (show h • c.1.1 = c.1.1 from congrArg Subtype.val c.2.1)⟩
      invFun := fun w => ⟨⟨w.1.1, (mem_twoRows bN bT _).2 (Or.inr w.1.2)⟩,
        Subtype.ext (show h • w.1.1 = w.1.1 from congrArg Subtype.val w.2), w.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {bN bT}

lemma unmarkedFix_eq (hne : ∀ x : Gs (Fin 3) .buckled, x • bN ≠ bT) (h : Gs (Fin 3) .buckled) :
    PowerSpec.unmarkedFix (markT bN bT n) h = orbitFix bN h := by
  rw [← fixRows_eq_orbitFix (rowsOf bN) bN (mem_generated_single _) h, ← natCard_fixRows]
  exact Nat.card_congr
    { toFun := fun c => ⟨⟨c.1.1, ((mem_twoRows bN bT _).1 c.1.2).resolve_right c.2.2⟩,
        Subtype.ext (show h • c.1.1 = c.1.1 from congrArg Subtype.val c.2.1)⟩
      invFun := fun w => ⟨⟨w.1.1, (mem_twoRows bN bT _).2 (Or.inl w.1.2)⟩,
        Subtype.ext (show h • w.1.1 = w.1.1 from congrArg Subtype.val w.2),
        not_mem_of_ne hne w.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (bN bT)

/-- The two-kind profile of `g`: whether it keeps the layers, and the marked
and unmarked rows fixed by `g` and by `g²`. -/
def tprofile (g : Gs (Fin 3) .buckled) : Bool × ℕ × ℕ × ℕ × ℕ :=
  (decide (g.2 = 1), orbitFix bT g, orbitFix bN g, orbitFix bT (g * g), orbitFix bN (g * g))

/-- The contribution of `g` to the generating polynomial, from its profile. -/
noncomputable def hterm (x : Bool × ℕ × ℕ × ℕ × ℕ) : ℕ[X] :=
  if x.1 then ((x.2.1 : ℕ[X]) * X + (x.2.2.1 : ℕ[X])) ^ n
  else ((x.2.1 : ℕ[X]) * X + (x.2.2.1 : ℕ[X])) ^ (n % 2) *
    ((x.2.2.2.1 : ℕ[X]) * X ^ 2 + (x.2.2.2.2 : ℕ[X])) ^ (n / 2)

lemma prod_cycles_of_eq_one {M : Type*} [CommMonoid M] (F : ℕ → M) :
    ∀ τ : Equiv.Perm (Fin n), τ = 1 →
      ∏ O : Cycles τ, F (minimalPeriod τ (cycleRep τ O)) = F 1 ^ n := by
  rintro τ rfl
  exact prod_cycles_one n F

lemma prod_cycles_of_eq_rev {M : Type*} [CommMonoid M] (F : ℕ → M) :
    ∀ τ : Equiv.Perm (Fin n), τ = Fin.revPerm →
      ∏ O : Cycles τ, F (minimalPeriod τ (cycleRep τ O)) = F 1 ^ (n % 2) * F 2 ^ (n / 2) := by
  rintro τ rfl
  exact prod_cycles_rev n F

variable {bN bT}

/-- The product over the cycles of `g` is `hterm` of its profile. -/
lemma prod_cycles_eq_hterm (hne : ∀ x : Gs (Fin 3) .buckled, x • bN ≠ bT)
    (g : Gs (Fin 3) .buckled) :
    ∏ O : Cycles ((twoP bN bT n).dom g),
        ((PowerSpec.markedFix (markT bN bT n)
            (g ^ minimalPeriod ((twoP bN bT n).dom g) (cycleRep ((twoP bN bT n).dom g) O)) :
              ℕ[X]) *
          X ^ minimalPeriod ((twoP bN bT n).dom g) (cycleRep ((twoP bN bT n).dom g) O) +
        (PowerSpec.unmarkedFix (markT bN bT n)
            (g ^ minimalPeriod ((twoP bN bT n).dom g) (cycleRep ((twoP bN bT n).dom g) O)) :
              ℕ[X])) =
      hterm n (tprofile bN bT g) := by
  let F : ℕ → ℕ[X] := fun L =>
    (PowerSpec.markedFix (markT bN bT n) (g ^ L) : ℕ[X]) * X ^ L +
      (PowerSpec.unmarkedFix (markT bN bT n) (g ^ L) : ℕ[X])
  show ∏ O : Cycles ((twoP bN bT n).dom g), F (minimalPeriod _ (cycleRep _ O)) = _
  rcases Z2.eq_one_or_eq_v g.2 with h | h
  · refine (prod_cycles_of_eq_one n F ((twoP bN bT n).dom g) (layerAct_of_eq_one h)).trans ?_
    simp only [F, hterm, tprofile, pow_one, markedFix_eq, unmarkedFix_eq n hne]
    split_ifs with hc
    · simp only [hc, ite_true]
    · exact (hc (decide_eq_true h)).elim
  · refine (prod_cycles_of_eq_rev n F ((twoP bN bT n).dom g) (layerAct_of_eq_v h)).trans ?_
    have hv : g.2 ≠ 1 := by
      rw [h]
      exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1)
    simp only [F, hterm, tprofile, pow_one, sq, markedFix_eq, unmarkedFix_eq n hne]
    split_ifs with hc
    · exact (hv (of_decide_eq_true hc)).elim
    · rfl

variable (bN bT)

/-- The orbits of the two-kind stacks, finitely many. -/
noncomputable instance : Fintype (Quotient (orbitRel (twoP bN bT n).G (twoP bN bT n).Fun)) :=
  Fintype.ofFinite _

/-- The generating polynomial `P_n`: the coefficient of `X^m` is the number
of inequivalent `n`-layer stacks with `m` layers of the marked kind. -/
noncomputable def twoGen : ℕ[X] :=
  ∑ Ω, (X : ℕ[X]) ^ PowerSpec.contentQ (markT_invariant bN bT n) Ω

lemma coeff_twoGen (m : ℕ) :
    (twoGen bN bT n).coeff m =
      Fintype.card {Ω : Quotient (orbitRel (twoP bN bT n).G (twoP bN bT n).Fun) //
        PowerSpec.contentQ (markT_invariant bN bT n) Ω = m} :=
  PowerSpec.coeff_content_poly (markT_invariant bN bT n) m

variable {bN bT}

/-- **The two-kind formula**: `12 · P_n = Σ_g hterm n (tprofile g)`. -/
lemma twelve_mul_twoGen (hne : ∀ x : Gs (Fin 3) .buckled, x • bN ≠ bT) :
    (12 : ℕ[X]) * twoGen bN bT n = ∑ g : Gs (Fin 3) .buckled, hterm n (tprofile bN bT g) := by
  have hG : (Fintype.card (twoP bN bT n).G : ℕ[X]) = 12 := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast card_Gs (Atom := Fin 3) (o := .buckled)
  rw [← hG, twoGen, PowerSpec.content_poly (markT_invariant bN bT n)]
  exact Finset.sum_congr rfl fun g _ => prod_cycles_eq_hterm n hne g

/-- The sum over the group, through the multiset of profiles. -/
lemma twelve_mul_twoGen_eq (hne : ∀ x : Gs (Fin 3) .buckled, x • bN ≠ bT)
    {p : Multiset (Bool × ℕ × ℕ × ℕ × ℕ)}
    (hp : (Finset.univ : Finset (Gs (Fin 3) .buckled)).val.map (tprofile bN bT) = p) :
    (12 : ℕ[X]) * twoGen bN bT n = (p.map (hterm n)).sum := by
  rw [twelve_mul_twoGen n hne, Finset.sum_eq_multiset_sum,
    show (fun g => hterm n (tprofile bN bT g)) = hterm n ∘ tprofile bN bT from rfl,
    ← Multiset.map_map, hp]

end TwoKinds

lemma twelve_ne_zero : (12 : ℕ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℕ[X] => p.coeff 0) h
  simp at this

/-! ## 1H and Janus 1H -/

/-- The 1H base row `[+0, *0, (+1−1)]` (MoS₂-type). -/
abbrev h1Base : Row3 := mkRow .zero (.fixed 0) (.pair 1 1)

/-- The Janus 1H base row `[+0, *0, (+1−2)]` (MoSSe-type; the base row of
option 7). -/
abbrev janusBase : Row3 := mkRow .zero (.fixed 0) (.pair 1 2)

/-- No symmetry turns a 1H row into a Janus row. -/
lemma h1_ne_janus : ∀ x : Gs (Fin 3) .buckled, x • h1Base ≠ janusBase := by
  decide +kernel

theorem hprofile_eq :
    (Finset.univ : Finset (Gs (Fin 3) .buckled)).val.map (tprofile h1Base janusBase) =
      {(true, 12, 6, 12, 6), (false, 0, 6, 12, 6), (true, 0, 0, 12, 6), (false, 0, 0, 12, 6),
        (true, 0, 0, 12, 6), (false, 0, 0, 12, 6), (true, 0, 0, 0, 0), (false, 0, 0, 0, 0),
        (true, 0, 0, 12, 6), (false, 0, 0, 12, 6), (true, 0, 0, 0, 0), (false, 0, 0, 0, 0)} := by
  decide +kernel

variable (n : ℕ)

/-- The generating polynomial of the 1H/Janus stacks by number of Janus
layers. -/
noncomputable abbrev heteroGen : ℕ[X] := twoGen h1Base janusBase n

/-- **The 1H/Janus heterostack polynomial, for every `n ≥ 1`.** -/
theorem heteroPoly (hn : 1 ≤ n) :
    (12 : ℕ[X]) * heteroGen n =
      (12 * X + 6) ^ n + (if n % 2 = 0 then 4 else 6) * (12 * X ^ 2 + 6) ^ (n / 2) := by
  rw [heteroGen, twelve_mul_twoGen_eq n h1_ne_janus hprofile_eq]
  have h0 : (0 : ℕ[X]) ^ n = 0 := zero_pow (by omega)
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h2 : (0 : ℕ[X]) ^ (n / 2) = 0 := zero_pow (by omega)
    simp [hterm, h, h0, h2]
    ring
  · simp [hterm, h, h0]

/-- Two layers: 5 stacks with no Janus layer (BPL), 12 with one, 16 with two
(BBU). -/
theorem heteroPoly_two : heteroGen 2 = 16 * X ^ 2 + 12 * X + 5 := by
  apply mul_left_cancel₀ twelve_ne_zero
  rw [heteroPoly 2 (by norm_num)]
  norm_num
  ring

/-- Three layers: 21 (BPL), 108, 222, 144 (BBU). -/
theorem heteroPoly_three : heteroGen 3 = 144 * X ^ 3 + 222 * X ^ 2 + 108 * X + 21 := by
  apply mul_left_cancel₀ twelve_ne_zero
  rw [heteroPoly 3 (by norm_num)]
  norm_num
  ring

/-- **No Janus layer**: for every `n ≥ 1`, the heterostacks with no Janus
layer are as many as the BPL configurations. -/
theorem hetero_no_janus (hn : 1 ≤ n) :
    12 * (heteroGen n).coeff 0 = Burnside.closedFormNumBPL n := by
  have h := congrArg (fun p : ℕ[X] => p.eval 0) (heteroPoly n hn)
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_ofNat, mul_zero, zero_add,
    zero_pow two_ne_zero] at h
  rw [coeff_zero_eq_eval_zero, h, Burnside.closedFormNumBPL]
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · simp [hp]
  · simp only [hp, one_ne_zero, ite_false, eval_ofNat]
    rw [show (n + 1) / 2 = n / 2 + 1 by omega, pow_succ]
    ring

/-! ## MoS₂ and WS₂ -/

/-- The MoS₂ base row `[+0, *0, (+2−2)]` (metal `0`, chalcogen `2`). -/
abbrev moBase : Row3 := mkRow .zero (.fixed 0) (.pair 2 2)

/-- The WS₂ base row `[+0, *1, (+2−2)]` (metal `1`, chalcogen `2`). -/
abbrev wBase : Row3 := mkRow .zero (.fixed 1) (.pair 2 2)

/-- No symmetry turns an MoS₂ row into a WS₂ row. -/
lemma mo_ne_w : ∀ x : Gs (Fin 3) .buckled, x • moBase ≠ wBase := by
  decide +kernel

theorem tmdProfile_eq :
    (Finset.univ : Finset (Gs (Fin 3) .buckled)).val.map (tprofile moBase wBase) =
      {(true, 6, 6, 6, 6), (false, 6, 6, 6, 6), (true, 0, 0, 6, 6), (false, 0, 0, 6, 6),
        (true, 0, 0, 6, 6), (false, 0, 0, 6, 6), (true, 0, 0, 0, 0), (false, 0, 0, 0, 0),
        (true, 0, 0, 6, 6), (false, 0, 0, 6, 6), (true, 0, 0, 0, 0), (false, 0, 0, 0, 0)} := by
  decide +kernel

/-- The generating polynomial of the MoS₂/WS₂ stacks by number of WS₂
layers. -/
noncomputable abbrev tmdGen : ℕ[X] := twoGen moBase wBase n

/-- **The MoS₂/WS₂ heterostack polynomial, for every `n ≥ 1`.** -/
theorem tmdPoly (hn : 1 ≤ n) :
    (12 : ℕ[X]) * tmdGen n =
      (6 * X + 6) ^ n + (if n % 2 = 0 then 4 else 6 * X + 6) * (6 * X ^ 2 + 6) ^ (n / 2) := by
  rw [tmdGen, twelve_mul_twoGen_eq n mo_ne_w tmdProfile_eq]
  have h0 : (0 : ℕ[X]) ^ n = 0 := zero_pow (by omega)
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h2 : (0 : ℕ[X]) ^ (n / 2) = 0 := zero_pow (by omega)
    simp [hterm, h, h0, h2]
    ring
  · simp [hterm, h, h0]

/-- Two layers: 5 MoS₂/MoS₂ and 5 WS₂/WS₂ stackings (BPL), 6 mixed. -/
theorem tmdPoly_two : tmdGen 2 = 5 * X ^ 2 + 6 * X + 5 := by
  apply mul_left_cancel₀ twelve_ne_zero
  rw [tmdPoly 2 (by norm_num)]
  norm_num
  ring

/-- Three layers: 21, 57, 57, 21. -/
theorem tmdPoly_three : tmdGen 3 = 21 * X ^ 3 + 57 * X ^ 2 + 57 * X + 21 := by
  apply mul_left_cancel₀ twelve_ne_zero
  rw [tmdPoly 3 (by norm_num)]
  norm_num
  ring

/-- **No WS₂ layer**: for every `n ≥ 1`, the MoS₂-only stacks are as many as
the BPL configurations. -/
theorem tmd_no_w (hn : 1 ≤ n) :
    12 * (tmdGen n).coeff 0 = Burnside.closedFormNumBPL n := by
  have h := congrArg (fun p : ℕ[X] => p.eval 0) (tmdPoly n hn)
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_ofNat, mul_zero, zero_add,
    zero_pow two_ne_zero] at h
  rw [coeff_zero_eq_eval_zero, h, Burnside.closedFormNumBPL]
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · simp [hp]
  · simp only [hp, one_ne_zero, ite_false, eval_add, eval_mul, eval_ofNat, eval_X, mul_zero,
      zero_add]
    rw [show (n + 1) / 2 = n / 2 + 1 by omega, pow_succ]
    ring

end Strata.Instances.JAM
