module

public import Strata.Framework.Kinds
public import Strata.Instances.JAM.Heterostacks

/-!
# The TMD family: MoS₂, WS₂, MoSe₂, WSe₂ stacks by composition

Four kinds of 1H layers on the buckled JAM spec over four species
(`0 = Mo`, `1 = W`, `2 = S`, `3 = Se`): `[+0, *M, (+X−X)]` for the metals
`M ∈ {Mo, W}` and chalcogens `X ∈ {S, Se}`. Stacks of `n` layers are
counted by their composition, one variable per kind
(`Framework/Kinds.lean`, ADR-0018 phase 3): with the power sums
`p₁ = X₀ + X₁ + X₂ + X₃`, `p₂ = X₀² + X₁² + X₂² + X₃²`, for every `n ≥ 1`

  `12 · N_n = (6 p₁)ⁿ + c_n (6 p₂)^⌊n/2⌋`,  `c_n = 4` (even), `6 p₁` (odd)

(`tmd4Poly`). Every kind has the BPL profile, so `N_n` is symmetric in the
four variables: it is the BPL count with the layers coloured. Two layers:
`P₂ = 3 p₁² + 2 p₂` (`tmd4Poly_two`); e.g. 5 stackings of one kind
(`3 + 2`), 6 of two given kinds. Setting the variables of MoSe₂ and WSe₂ to
zero recovers MoS₂/WS₂ (`Heterostacks.lean`, `tmdPoly`).

## References

- [ADR-0018](../../../docs/adr/0018-polya-de-bruijn-bridge.md).
-/

@[expose] public section

namespace Strata.Instances.JAM

open Strata Strata.Framework Strata.Framework.ColumnarSpec MvPolynomial

/-- The four base rows: MoS₂, WS₂, MoSe₂, WSe₂. -/
def tmdBase : Fin 4 → (jamSpec (Fin 4) .buckled).Row :=
  ![mkRow .zero (.fixed 0) (.pair 2 2), mkRow .zero (.fixed 1) (.pair 2 2),
    mkRow .zero (.fixed 0) (.pair 3 3), mkRow .zero (.fixed 1) (.pair 3 3)]

/-- No symmetry turns one TMD into another. -/
lemma tmd_distinct : Distinct tmdBase := by
  unfold Distinct
  decide +kernel

/-- The profile: every kind behaves as BPL. -/
theorem tmd4Profile_eq :
    (Finset.univ : Finset (Gs (Fin 4) .buckled)).val.map (profileKinds tmdBase epsJ) =
      {(true, fun _ => 6, fun _ => 6), (false, fun _ => 6, fun _ => 6),
        (true, fun _ => 0, fun _ => 6), (false, fun _ => 0, fun _ => 6),
        (true, fun _ => 0, fun _ => 6), (false, fun _ => 0, fun _ => 6),
        (true, fun _ => 0, fun _ => 0), (false, fun _ => 0, fun _ => 0),
        (true, fun _ => 0, fun _ => 6), (false, fun _ => 0, fun _ => 6),
        (true, fun _ => 0, fun _ => 0), (false, fun _ => 0, fun _ => 0)} := by
  decide +kernel

variable (n : ℕ)

/-- The generating polynomial of the TMD stacks by composition. -/
noncomputable abbrev tmd4Gen : MvPolynomial (Fin 4) ℕ := kGen n tmd_distinct

/-- The power sums `p₁`, `p₂`. -/
noncomputable abbrev p1 : MvPolynomial (Fin 4) ℕ := ∑ i, X i
noncomputable abbrev p2 : MvPolynomial (Fin 4) ℕ := ∑ i, X i ^ 2

lemma card_G4 : (Fintype.card (Gs (Fin 4) .buckled) : MvPolynomial (Fin 4) ℕ) = 12 := by
  rw [← Nat.card_eq_fintype_card]
  exact_mod_cast card_Gs (Atom := Fin 4) (o := .buckled)

/-- **The TMD polynomial, for every `n ≥ 1`.** -/
theorem tmd4Poly (hn : 1 ≤ n) :
    (12 : MvPolynomial (Fin 4) ℕ) * tmd4Gen n =
      (6 * p1) ^ n + (if n % 2 = 0 then 4 else 6 * p1) * (6 * p2) ^ (n / 2) := by
  have h := card_mul_kGen_eq n (jam_isFlip (Fin 4)) tmd_distinct tmd4Profile_eq
  rw [card_G4] at h
  rw [tmd4Gen, h]
  have h0 : (0 : MvPolynomial (Fin 4) ℕ) ^ n = 0 := zero_pow (by omega)
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · have h2 : (0 : MvPolynomial (Fin 4) ℕ) ^ (n / 2) = 0 := zero_pow (by omega)
    simp [kterm, hp, h0, h2, ← Finset.mul_sum]
    ring
  · simp [kterm, hp, h0, ← Finset.mul_sum]

lemma twelve_ne_zero4 : (12 : MvPolynomial (Fin 4) ℕ) ≠ 0 := by
  intro h
  have := congrArg (fun p : MvPolynomial (Fin 4) ℕ => p.coeff 0) h
  simp at this

/-- **Two layers**: `P₂ = 3 p₁² + 2 p₂`. -/
theorem tmd4Poly_two : tmd4Gen 2 = 3 * p1 ^ 2 + 2 * p2 := by
  apply mul_left_cancel₀ twelve_ne_zero4
  rw [tmd4Poly 2 (by norm_num)]
  norm_num
  ring

end Strata.Instances.JAM
