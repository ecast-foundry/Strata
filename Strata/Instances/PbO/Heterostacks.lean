module

public import Strata.Framework.TwoKinds
public import Strata.Instances.PbO.Stacks
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Heterostacks on the PbO-type cell, counted by composition

Stacks that mix two kinds of PbO-type layers, under the group of the
scaffold (order 64, `pboSpec_isFlip`), counted by the number of layers of
the marked kind (ADR-0018, phase 2; the general formula is
`ColumnarSpec.card_mul_twoGen`, `Framework/TwoKinds.lean`).

Species `0 = Fe`, `1 = Se`, `2 = Te` (`Vertical.lean`).

- **FeSe / FeTe** (`[Fe, Se↑, Fe, Se↓]`, `[Fe, Te↑, Fe, Te↓]`), marked: FeTe.
  For every `n ≥ 1`,
  `16 · N_n = (4X + 4)ⁿ + 2 (2X + 2)ⁿ + c_n (4X² + 4)^⌊n/2⌋`,
  `c_n = 6` (even `n`), `8X + 8` (odd `n`).
  `P₂ = 3X² + 3X + 3`, `P₃ = 7X³ + 17X² + 17X + 7`: palindromic (exchanging
  Se and Te), with the FeSe-type count (`orbits_fese`) at both ends.
- **FeSe / Janus FeSeTe** (`[Fe, Se↑, Fe, Se↓]`, `[Fe, Se↑, Fe, Te↓]`),
  marked: Janus. For every `n ≥ 1`,
  `16 · N_n = (8X + 4)ⁿ + 2 (4X + 2)ⁿ + c_n (8X² + 4)^⌊n/2⌋`,
  `c_n = 6` (even), `8` (odd).
  `P₂ = 9X² + 6X + 3`, `P₃ = 40X³ + 64X² + 30X + 7`: the extremes are the
  FeSe-type count (no Janus layer) and the Janus count (`orbits_janus`).

The model is commensurate: every layer has the cell of the scaffold (FeSe
and FeTe differ by about 5 % in lattice parameter).

## Main results

- `card_feteRows`, `profile_fete`, **`orbits_fete`**: FeTe layers alone have
  the profile and the count of FeSe-type layers (exchanging Se and Te).
- **`feTePoly`**, `feTePoly_two`, `feTePoly_three`, **`fete_no_te`**.
- **`seTePoly`**, `seTePoly_two`, `seTePoly_three`.

## References

- [ADR-0018](../../../docs/adr/0018-polya-de-bruijn-bridge.md),
  [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.PbO

open Strata.Framework Strata.Framework.ColumnarSpec Strata.Alphabets Polynomial

/-- Te above the plane. -/
def teUp : (heightSlots 1).Config (Fin 3) :=
  ⟨fun (s : Fin 3) => if s = 2 then some 2 else none, by unfold SlotModel.Admissible; decide⟩

/-- **The FeTe row**: as FeSe, with Te above and below. -/
def feteRow : (vSpec (Fin 3)).Row := ![fe, teUp, fe, teDown]

/-- FeTe rows: the orbit of `feteRow`. -/
abbrev feteRows : RowSystem (vSpec (Fin 3)) :=
  RowSystem.generated (({feteRow} : Finset _) : Set _)

/-- **`q = 4`**, as for FeSe. -/
theorem card_feteRows : (Finset.univ.filter (· ∈ feteRows)).card = 4 := by
  rw [ColumnarSpec.card_generated_singleton]
  decide +kernel

/-- The profile of the FeTe rows is that of the FeSe-type rows. -/
theorem profile_fete :
    (Finset.univ : Finset (vSpec (Fin 3)).G).val.map ((vSpec (Fin 3)).profile eps feteRows) =
      profileFeSe :=
  (ColumnarSpec.profile_eq_orbit eps feteRows feteRow (fun _ => ColumnarSpec.mem_generated_singleton)).trans
    (by decide +kernel)

/-- **Stacks of FeTe layers**: the count of FeSe-type stacks (`orbits_fese`). -/
theorem orbits_fete (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (vSpec (Fin 3)).G (feteRows.chains n))) * 16 =
      4 ^ n + 2 * 2 ^ n + 4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2)) := by
  have h := (vSpec (Fin 3)).burnside_profile eps feteRows (pboSpec_isFlip _ _ _) n
  rw [natCard_vSpec_G, profile_fete, sum_profileFeSe n hn] at h
  omega

/-- The four FeSe-type rows (`feseRows`), listed. -/
def feseList : List (vSpec (Fin 3)).Row :=
  [![fe, seUp, fe, seDown], ![fe, seDown, fe, seUp], ![seUp, fe, seDown, fe],
    ![seDown, fe, seUp, fe]]

/-- The four FeTe rows, listed. -/
def feteList : List (vSpec (Fin 3)).Row :=
  [![fe, teUp, fe, teDown], ![fe, teDown, fe, teUp], ![teUp, fe, teDown, fe],
    ![teDown, fe, teUp, fe]]

/-- The eight Janus rows (`janusRows`), listed. -/
def janusList : List (vSpec (Fin 3)).Row :=
  [![fe, seUp, fe, teDown], ![fe, teDown, fe, seUp], ![seUp, fe, teDown, fe],
    ![teDown, fe, seUp, fe], ![fe, seDown, fe, teUp], ![fe, teUp, fe, seDown],
    ![seDown, fe, teUp, fe], ![teUp, fe, seDown, fe]]

lemma feseList_nodup : feseList.Nodup := by decide +kernel
lemma feteList_nodup : feteList.Nodup := by decide +kernel
lemma janusList_nodup : janusList.Nodup := by decide +kernel
lemma fese_mem : ∀ x : (vSpec (Fin 3)).G, x • feseRow ∈ feseList := by decide +kernel
lemma fete_mem : ∀ x : (vSpec (Fin 3)).G, x • feteRow ∈ feteList := by decide +kernel
lemma janus_mem : ∀ x : (vSpec (Fin 3)).G, x • janusRow ∈ janusList := by decide +kernel
lemma fese_reach : ∀ w ∈ feseList, ∃ x : (vSpec (Fin 3)).G, x • feseRow = w :=
  reach_of_card feseRow feseList feseList_nodup fese_mem (by decide +kernel)
lemma fete_reach : ∀ w ∈ feteList, ∃ x : (vSpec (Fin 3)).G, x • feteRow = w :=
  reach_of_card feteRow feteList feteList_nodup fete_mem (by decide +kernel)
lemma janus_reach : ∀ w ∈ janusList, ∃ x : (vSpec (Fin 3)).G, x • janusRow = w :=
  reach_of_card janusRow janusList janusList_nodup janus_mem (by decide +kernel)

lemma card_vG : (Fintype.card (vSpec (Fin 3)).G : ℕ[X]) = 64 := by
  exact_mod_cast card_G

lemma four_ne_zero' : (4 : ℕ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℕ[X] => p.coeff 0) h
  simp at this

lemma sixteen_ne_zero : (16 : ℕ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℕ[X] => p.coeff 0) h
  simp at this

/-! ## FeSe and FeTe -/

/-- No symmetry turns an FeSe row into an FeTe row. -/
lemma fese_ne_fete : ∀ x : (vSpec (Fin 3)).G, x • feseRow ≠ feteRow := by
  decide +kernel

/-- The two-kind profile of FeSe/FeTe: the FeSe profile, doubled. -/
def profileFeTe : Multiset (Bool × ℕ × ℕ × ℕ × ℕ) :=
  Multiset.replicate 4 (true, 4, 4, 4, 4) + Multiset.replicate 4 (false, 4, 4, 4, 4) +
  Multiset.replicate 8 (true, 0, 0, 0, 0) + Multiset.replicate 8 (false, 0, 0, 0, 0) +
  Multiset.replicate 8 (true, 2, 2, 4, 4) + Multiset.replicate 8 (false, 2, 2, 4, 4) +
  Multiset.replicate 12 (true, 0, 0, 4, 4) + Multiset.replicate 12 (false, 0, 0, 4, 4)

theorem profile_feTe :
    (Finset.univ : Finset (vSpec (Fin 3)).G).val.map (profileTwoKinds feseRow feteRow eps) =
      profileFeTe := by
  rw [profileTwoKinds_eq_list (bN := feseRow) (bT := feteRow) (ε := eps) feseList feteList feseList_nodup feteList_nodup fese_mem fese_reach
    fete_mem fete_reach]
  decide +kernel

variable (n : ℕ)

/-- The generating polynomial of the FeSe/FeTe stacks by number of FeTe
layers. -/
noncomputable abbrev feteGen : ℕ[X] := twoGen feseRow feteRow n

/-- **The FeSe/FeTe heterostack polynomial, for every `n ≥ 1`.** -/
theorem feTePoly (hn : 1 ≤ n) :
    (16 : ℕ[X]) * feteGen n =
      (4 * X + 4) ^ n + 2 * (2 * X + 2) ^ n +
        (if n % 2 = 0 then 6 else 8 * X + 8) * (4 * X ^ 2 + 4) ^ (n / 2) := by
  have h := card_mul_twoGen_eq n (pboSpec_isFlip _ _ _) fese_ne_fete profile_feTe
  rw [card_vG] at h
  apply mul_left_cancel₀ four_ne_zero'
  rw [← mul_assoc, show (4 : ℕ[X]) * 16 = 64 by norm_num, feteGen, h]
  have h0 : (0 : ℕ[X]) ^ n = 0 := zero_pow (by omega)
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · have h2 : (0 : ℕ[X]) ^ (n / 2) = 0 := zero_pow (by omega)
    simp [profileFeTe, hterm, hp, h0, h2]
    ring
  · simp [profileFeTe, hterm, hp, h0]
    ring

/-- Two layers: 3 FeSe/FeSe stackings, 3 mixed, 3 FeTe/FeTe. -/
theorem feTePoly_two : feteGen 2 = 3 * X ^ 2 + 3 * X + 3 := by
  apply mul_left_cancel₀ sixteen_ne_zero
  rw [feTePoly 2 (by norm_num)]
  norm_num
  ring

/-- Three layers: 7, 17, 17, 7. -/
theorem feTePoly_three : feteGen 3 = 7 * X ^ 3 + 17 * X ^ 2 + 17 * X + 7 := by
  apply mul_left_cancel₀ sixteen_ne_zero
  rw [feTePoly 3 (by norm_num)]
  norm_num
  ring

/-- **No FeTe layer**: for every `n ≥ 2`, the FeSe-only stacks are as many as
the stacks of FeSe-type layers (`orbits_fese`). -/
theorem fete_no_te (hn : 2 ≤ n) :
    (feteGen n).coeff 0 =
      Nat.card (Quotient (MulAction.orbitRel (vSpec (Fin 3)).G (feseRows.chains n))) := by
  have hc := orbits_fese n hn
  have h := congrArg (fun p : ℕ[X] => p.eval 0) (feTePoly n (by omega))
  rw [coeff_zero_eq_eval_zero]
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · simp [hp] at h hc
    omega
  · simp [hp] at h hc
    omega

/-! ## FeSe and Janus FeSeTe -/

/-- No symmetry turns an FeSe row into a Janus row. -/
lemma fese_ne_janus : ∀ x : (vSpec (Fin 3)).G, x • feseRow ≠ janusRow := by
  decide +kernel

/-- The two-kind profile of FeSe/Janus: no element that turns the stack over
fixes a Janus row. -/
def profileSeTe : Multiset (Bool × ℕ × ℕ × ℕ × ℕ) :=
  Multiset.replicate 4 (true, 8, 4, 8, 4) + Multiset.replicate 4 (false, 0, 4, 8, 4) +
  Multiset.replicate 8 (true, 0, 0, 0, 0) + Multiset.replicate 8 (false, 0, 0, 0, 0) +
  Multiset.replicate 8 (true, 4, 2, 8, 4) + Multiset.replicate 8 (false, 0, 2, 8, 4) +
  Multiset.replicate 12 (true, 0, 0, 8, 4) + Multiset.replicate 12 (false, 0, 0, 8, 4)

theorem profile_seTe :
    (Finset.univ : Finset (vSpec (Fin 3)).G).val.map (profileTwoKinds feseRow janusRow eps) =
      profileSeTe := by
  rw [profileTwoKinds_eq_list (bN := feseRow) (bT := janusRow) (ε := eps) feseList janusList feseList_nodup janusList_nodup fese_mem fese_reach
    janus_mem janus_reach]
  decide +kernel

/-- The generating polynomial of the FeSe/Janus stacks by number of Janus
layers. -/
noncomputable abbrev seTeGen : ℕ[X] := twoGen feseRow janusRow n

/-- **The FeSe/Janus heterostack polynomial, for every `n ≥ 1`.** -/
theorem seTePoly (hn : 1 ≤ n) :
    (16 : ℕ[X]) * seTeGen n =
      (8 * X + 4) ^ n + 2 * (4 * X + 2) ^ n +
        (if n % 2 = 0 then 6 else 8) * (8 * X ^ 2 + 4) ^ (n / 2) := by
  have h := card_mul_twoGen_eq n (pboSpec_isFlip _ _ _) fese_ne_janus profile_seTe
  rw [card_vG] at h
  apply mul_left_cancel₀ four_ne_zero'
  rw [← mul_assoc, show (4 : ℕ[X]) * 16 = 64 by norm_num, seTeGen, h]
  have h0 : (0 : ℕ[X]) ^ n = 0 := zero_pow (by omega)
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · have h2 : (0 : ℕ[X]) ^ (n / 2) = 0 := zero_pow (by omega)
    simp [profileSeTe, hterm, hp, h0, h2]
    ring
  · simp [profileSeTe, hterm, hp, h0]
    ring

/-- Two layers: 3 with no Janus layer, 6 with one, 9 all Janus. -/
theorem seTePoly_two : seTeGen 2 = 9 * X ^ 2 + 6 * X + 3 := by
  apply mul_left_cancel₀ sixteen_ne_zero
  rw [seTePoly 2 (by norm_num)]
  norm_num
  ring

/-- Three layers: 7, 30, 64, 40. -/
theorem seTePoly_three : seTeGen 3 = 40 * X ^ 3 + 64 * X ^ 2 + 30 * X + 7 := by
  apply mul_left_cancel₀ sixteen_ne_zero
  rw [seTePoly 3 (by norm_num)]
  norm_num
  ring

end Strata.Instances.PbO
