module

public import Strata.Framework.TwoKinds
public import Strata.Instances.JAM.Extended
public import Strata.Instances.JAM.Dichotomy

/-!
# Heterostacks: two kinds of JAM layers, counted by composition

Stacks that mix two kinds of layers on the buckled JAM spec over three
species, each kind the orbit of one base row, no symmetry turning one kind
into the other. Every stack is counted by its number of layers of the
**marked** kind (ADR-0018, phase 2).

The general formula is `ColumnarSpec.card_mul_twoGen`
(`Framework/TwoKinds.lean`); here the spec is a flip spec through `epsJ`
(`jam_isFlip`), and the twelve group elements enter through the two-kind
profile `profileTwoKinds`, computed by the kernel on the group.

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

- `jam_isFlip`, `twelve_mul_twoGen_eq`: JAM as a flip spec, `12 · P_n` from a profile.
- **`heteroPoly`**, `heteroPoly_two`, `heteroPoly_three`, **`hetero_no_janus`**.
- **`tmdPoly`**, `tmdPoly_two`, `tmdPoly_three`, **`tmd_no_w`**.

## References

- [ADR-0018](../../../docs/adr/0018-polya-de-bruijn-bridge.md).
-/

@[expose] public section

namespace Strata.Instances.JAM

open Strata Strata.Framework Strata.Framework.ColumnarSpec Polynomial MulAction Function

/-- The row type of the buckled JAM spec over three species. -/
abbrev Row3 : Type := (jamSpec (Fin 3) .buckled).Row

/-- Whether an element turns the stack over. -/
def epsJ {Atom : Type} : Gs Atom .buckled →* Multiplicative (ZMod 2) := MonoidHom.snd _ _

/-- The buckled JAM spec is a flip spec through `epsJ`, for any species. -/
lemma jam_isFlip (Atom : Type) : (jamSpec Atom .buckled).toSpec.IsFlip epsJ := fun k =>
  MonoidHom.ext fun g => by
    rcases Z2.eq_one_or_eq_v g.2 with h | h
    · exact (layerAct_of_eq_one (n := k) h).trans
        (by rw [MonoidHom.comp_apply, show epsJ g = 1 from h, map_one])
    · exact (layerAct_of_eq_v (n := k) h).trans
        (by rw [MonoidHom.comp_apply, show epsJ g = Z2.v from h, flipLayers_v])

lemma card_G3 : (Fintype.card (Gs (Fin 3) .buckled) : ℕ[X]) = 12 := by
  rw [← Nat.card_eq_fintype_card]
  exact_mod_cast card_Gs (Atom := Fin 3) (o := .buckled)

/-- `12 · P_n` through a multiset of profiles. -/
lemma twelve_mul_twoGen_eq {bN bT : Row3} (n : ℕ) (hne : ∀ x : Gs (Fin 3) .buckled, x • bN ≠ bT)
    {p : Multiset (Bool × ℕ × ℕ × ℕ × ℕ)}
    (hp : (Finset.univ : Finset (Gs (Fin 3) .buckled)).val.map (profileTwoKinds bN bT epsJ) = p) :
    (12 : ℕ[X]) * twoGen bN bT n = (p.map (hterm n)).sum := by
  rw [← card_G3]
  exact card_mul_twoGen_eq n (jam_isFlip _) hne hp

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
    (Finset.univ : Finset (Gs (Fin 3) .buckled)).val.map (profileTwoKinds h1Base janusBase epsJ) =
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
    (Finset.univ : Finset (Gs (Fin 3) .buckled)).val.map (profileTwoKinds moBase wBase epsJ) =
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
