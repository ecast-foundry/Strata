module

public import Strata.Framework.PolyaContent
public import Strata.Instances.JAM.Extended
public import Strata.Instances.JAM.Dichotomy

/-!
# Heterostacks: 1H and Janus 1H layers, counted by composition

Stacks that mix two kinds of 1H layers on the buckled JAM spec over three
species: the **1H** layer `[+0, *0, (+1−1)]` (MoS₂-type: metal `0`, the same
chalcogen `1` above and below) and the **Janus 1H** layer `[+0, *0, (+1−2)]`
(MoSSe-type: chalcogens `1` and `2`). The valid rows are the union of their
orbits (6 + 12 = 18 rows), and every stack is counted by its **number of
Janus layers** (ADR-0018, phase 2).

By Pólya's theorem with content (`PowerSpec.content_poly`) on the rows view
(`RowSystem.toPower`), with the Janus rows marked:

  `12 · P_n(X) = (12X + 6)ⁿ + c_n · (12X² + 6)^⌊n/2⌋`,  `c_n = 4` (`n` even), `6` (`n` odd),

for every `n ≥ 1` (`heteroPoly`), where the coefficient of `X^m` in `P_n` is
the number of inequivalent `n`-layer stacks with `m` Janus layers
(`PowerSpec.coeff_content_poly`). The twelve group elements enter through a
two-kind profile (`hprofile`): whether `g` keeps the layers, and the Janus
and 1H rows fixed by `g` and `g²`, computed on the group by the kernel.

## Main results

- **`heteroPoly`**: the generating polynomial, every `n ≥ 1`.
- **`heteroPoly_two`**, **`heteroPoly_three`**: `P₂ = 16X² + 12X + 5`,
  `P₃ = 144X³ + 222X² + 108X + 21`. The extremes are the BPL counts
  (no Janus layer: 5, 21) and the BBU counts (all Janus: 16, 144).
- **`hetero_no_janus`**: for every `n ≥ 1`, the stacks with no Janus layer
  are as many as the BPL configurations (`closedFormNumBPL`).

## References

- [ADR-0018](../../../docs/adr/0018-polya-de-bruijn-bridge.md).
-/

@[expose] public section

namespace Strata.Instances.JAM

open Strata Strata.Framework Polynomial MulAction Function

/-! ## The rows -/

/-- The 1H base row `[+0, *0, (+1−1)]`. -/
abbrev h1Base : (jamSpec (Fin 3) .buckled).Row := mkRow .zero (.fixed 0) (.pair 1 1)

/-- The Janus 1H base row `[+0, *0, (+1−2)]` (the base row of option 7). -/
abbrev janusBase : (jamSpec (Fin 3) .buckled).Row := mkRow .zero (.fixed 0) (.pair 1 2)

/-- The 1H rows: the orbit of `h1Base`. -/
abbrev h1Rows : RowSystem (jamSpec (Fin 3) .buckled) :=
  RowSystem.generated (({h1Base} : Finset (jamSpec (Fin 3) .buckled).Row) : Set _)

/-- The rows of the heterostacks: 1H and Janus 1H. -/
abbrev heteroRows : RowSystem (jamSpec (Fin 3) .buckled) :=
  RowSystem.generated (({h1Base, janusBase} : Finset (jamSpec (Fin 3) .buckled).Row) : Set _)

lemma mem_heteroRows (w : (jamSpec (Fin 3) .buckled).Row) :
    w ∈ heteroRows ↔ w ∈ h1Rows ∨ w ∈ opt7Rows := by
  show w ∈ RowSystem.generated _ ↔ w ∈ RowSystem.generated _ ∨
    w ∈ RowSystem.generated (({janusBase} : Finset (jamSpec (Fin 3) .buckled).Row) : Set _)
  rw [mem_generated_single, mem_generated_single, RowSystem.mem_generated]
  constructor
  · rintro ⟨b, hb, g, rfl⟩
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hb
    · exact Or.inl ⟨g, rfl⟩
    · rw [Finset.mem_singleton.1 hb]
      exact Or.inr ⟨g, rfl⟩
  · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact ⟨h1Base, Finset.mem_coe.2 (Finset.mem_insert_self _ _), g, rfl⟩
    · exact ⟨janusBase, Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        g, rfl⟩

/-- No symmetry turns a 1H row into a Janus row. -/
lemma h1_ne_janus : ∀ x : Gs (Fin 3) .buckled, x • h1Base ≠ janusBase := by
  decide +kernel

lemma not_mem_opt7_of_mem_h1 {w : (jamSpec (Fin 3) .buckled).Row} (hw : w ∈ h1Rows) :
    w ∉ opt7Rows := by
  rw [mem_generated_single] at hw
  show ¬ w ∈ RowSystem.generated (({janusBase} : Finset (jamSpec (Fin 3) .buckled).Row) : Set _)
  rw [mem_generated_single]
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hw
  apply h1_ne_janus (y⁻¹ * x)
  rw [mul_smul, ← hy, inv_smul_smul]

/-! ## The power action and the Janus marks -/

variable (n : ℕ)

/-- The heterostacks of `n` layers as colourings of the layers by rows. -/
abbrev heteroP : PowerSpec := heteroRows.toPower n

/-- The marked colours: the Janus rows. -/
def janusMark : Set (heteroP n).C := {c | (show heteroRows from c).1 ∈ opt7Rows}

instance : DecidablePred (· ∈ janusMark n) := fun c =>
  inferInstanceAs (Decidable ((show heteroRows from c).1 ∈ opt7Rows))

lemma janusMark_invariant : PowerSpec.IsInvariant (janusMark n) := fun g c =>
  SubMulAction.smul_mem_iff' opt7Rows (show Gs (Fin 3) .buckled from g)
    (x := (show heteroRows from c).1)

instance : Fintype (heteroP n).G := inferInstanceAs (Fintype (Gs (Fin 3) .buckled))
instance : Fintype (heteroP n).D := inferInstanceAs (Fintype (Fin n))
instance : DecidableEq (heteroP n).D := inferInstanceAs (DecidableEq (Fin n))
instance : Fintype (heteroP n).C := inferInstanceAs (Fintype heteroRows)
instance : DecidableEq (heteroP n).C := inferInstanceAs (DecidableEq heteroRows)

lemma markedFix_eq (h : Gs (Fin 3) .buckled) :
    PowerSpec.markedFix (janusMark n) h = orbitFix janusBase h := by
  rw [← fixRows_eq_orbitFix opt7Rows janusBase (mem_generated_single _) h, ← natCard_fixRows]
  exact Nat.card_congr
    { toFun := fun c => ⟨⟨c.1.1, c.2.2⟩,
        Subtype.ext (show h • c.1.1 = c.1.1 from congrArg Subtype.val c.2.1)⟩
      invFun := fun w => ⟨⟨w.1.1, (mem_heteroRows _).2 (Or.inr w.1.2)⟩,
        Subtype.ext (show h • w.1.1 = w.1.1 from congrArg Subtype.val w.2), w.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma unmarkedFix_eq (h : Gs (Fin 3) .buckled) :
    PowerSpec.unmarkedFix (janusMark n) h = orbitFix h1Base h := by
  rw [← fixRows_eq_orbitFix h1Rows h1Base (mem_generated_single _) h, ← natCard_fixRows]
  exact Nat.card_congr
    { toFun := fun c => ⟨⟨c.1.1, ((mem_heteroRows _).1 c.1.2).resolve_right c.2.2⟩,
        Subtype.ext (show h • c.1.1 = c.1.1 from congrArg Subtype.val c.2.1)⟩
      invFun := fun w => ⟨⟨w.1.1, (mem_heteroRows _).2 (Or.inl w.1.2)⟩,
        Subtype.ext (show h • w.1.1 = w.1.1 from congrArg Subtype.val w.2),
        not_mem_opt7_of_mem_h1 w.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ## The two-kind profile -/

/-- Whether `g` keeps the layers, and the Janus and 1H rows fixed by `g` and
by `g²`. -/
def hprofile (g : Gs (Fin 3) .buckled) : Bool × ℕ × ℕ × ℕ × ℕ :=
  (decide (g.2 = 1), orbitFix janusBase g, orbitFix h1Base g, orbitFix janusBase (g * g),
    orbitFix h1Base (g * g))

/-- The contribution of `g` to the generating polynomial, from its profile. -/
noncomputable def hterm (x : Bool × ℕ × ℕ × ℕ × ℕ) : ℕ[X] :=
  if x.1 then ((x.2.1 : ℕ[X]) * X + (x.2.2.1 : ℕ[X])) ^ n
  else ((x.2.1 : ℕ[X]) * X + (x.2.2.1 : ℕ[X])) ^ (n % 2) *
    ((x.2.2.2.1 : ℕ[X]) * X ^ 2 + (x.2.2.2.2 : ℕ[X])) ^ (n / 2)

theorem hprofile_eq :
    (Finset.univ : Finset (Gs (Fin 3) .buckled)).val.map hprofile =
      {(true, 12, 6, 12, 6), (false, 0, 6, 12, 6), (true, 0, 0, 12, 6), (false, 0, 0, 12, 6),
        (true, 0, 0, 12, 6), (false, 0, 0, 12, 6), (true, 0, 0, 0, 0), (false, 0, 0, 0, 0),
        (true, 0, 0, 12, 6), (false, 0, 0, 12, 6), (true, 0, 0, 0, 0), (false, 0, 0, 0, 0)} := by
  decide +kernel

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

/-- The product over the cycles of `g` is `hterm` of its profile. -/
lemma prod_cycles_eq_hterm (g : Gs (Fin 3) .buckled) :
    ∏ O : Cycles ((heteroP n).dom g),
        ((PowerSpec.markedFix (janusMark n)
            (g ^ minimalPeriod ((heteroP n).dom g) (cycleRep ((heteroP n).dom g) O)) : ℕ[X]) *
          X ^ minimalPeriod ((heteroP n).dom g) (cycleRep ((heteroP n).dom g) O) +
        (PowerSpec.unmarkedFix (janusMark n)
            (g ^ minimalPeriod ((heteroP n).dom g) (cycleRep ((heteroP n).dom g) O)) : ℕ[X])) =
      hterm n (hprofile g) := by
  let F : ℕ → ℕ[X] := fun L =>
    (PowerSpec.markedFix (janusMark n) (g ^ L) : ℕ[X]) * X ^ L +
      (PowerSpec.unmarkedFix (janusMark n) (g ^ L) : ℕ[X])
  show ∏ O : Cycles ((heteroP n).dom g), F (minimalPeriod _ (cycleRep _ O)) = _
  rcases Z2.eq_one_or_eq_v g.2 with h | h
  · refine (prod_cycles_of_eq_one n F ((heteroP n).dom g) (layerAct_of_eq_one h)).trans ?_
    simp only [F, hterm, hprofile, pow_one, markedFix_eq, unmarkedFix_eq]
    split_ifs with hc
    · simp only [hc, ite_true]
    · exact (hc (decide_eq_true h)).elim
  · refine (prod_cycles_of_eq_rev n F ((heteroP n).dom g) (layerAct_of_eq_v h)).trans ?_
    have hv : g.2 ≠ 1 := by
      rw [h]
      exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1)
    simp only [F, hterm, hprofile, pow_one, sq, markedFix_eq, unmarkedFix_eq]
    split_ifs with hc
    · exact (hv (of_decide_eq_true hc)).elim
    · rfl

/-! ## The generating polynomial -/

/-- The orbits of the heterostacks, finitely many. -/
noncomputable instance : Fintype (Quotient (orbitRel (heteroP n).G (heteroP n).Fun)) :=
  Fintype.ofFinite _

/-- The generating polynomial `P_n`: the coefficient of `X^m` is the number of
inequivalent `n`-layer heterostacks with `m` Janus layers. -/
noncomputable def heteroGen : ℕ[X] :=
  ∑ Ω, (X : ℕ[X]) ^ PowerSpec.contentQ (janusMark_invariant n) Ω

lemma coeff_heteroGen (m : ℕ) :
    (heteroGen n).coeff m =
      Fintype.card {Ω : Quotient (orbitRel (heteroP n).G (heteroP n).Fun) //
        PowerSpec.contentQ (janusMark_invariant n) Ω = m} :=
  PowerSpec.coeff_content_poly (janusMark_invariant n) m

lemma twelve_mul_heteroGen :
    (12 : ℕ[X]) * heteroGen n =
      ∑ g : Gs (Fin 3) .buckled, hterm n (hprofile g) := by
  have hG : (Fintype.card (heteroP n).G : ℕ[X]) = 12 := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast card_Gs (Atom := Fin 3) (o := .buckled)
  rw [← hG, heteroGen, PowerSpec.content_poly (janusMark_invariant n)]
  exact Finset.sum_congr rfl fun g _ => prod_cycles_eq_hterm n g

/-- **The heterostack polynomial, for every `n ≥ 1`.** -/
theorem heteroPoly (hn : 1 ≤ n) :
    (12 : ℕ[X]) * heteroGen n =
      (12 * X + 6) ^ n + (if n % 2 = 0 then 4 else 6) * (12 * X ^ 2 + 6) ^ (n / 2) := by
  rw [twelve_mul_heteroGen, Finset.sum_eq_multiset_sum,
    show (fun g => hterm n (hprofile g)) = hterm n ∘ hprofile from rfl, ← Multiset.map_map,
    hprofile_eq]
  have h0 : (0 : ℕ[X]) ^ n = 0 := zero_pow (by omega)
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h2 : (0 : ℕ[X]) ^ (n / 2) = 0 := zero_pow (by omega)
    simp [hterm, h, h0, h2]
    ring
  · simp [hterm, h, h0]

/-! ## Small stacks and the extremes -/

lemma twelve_ne_zero : (12 : ℕ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℕ[X] => p.coeff 0) h
  simp at this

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

end Strata.Instances.JAM
