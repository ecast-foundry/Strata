module

public import Strata.Framework.Cycles
public import Strata.Framework.Spec
public import Strata.Framework.ProductSpec
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# FixedPoints: fixed chains by cycles, and Burnside for any columnar `G`-set

For a columnar spec `S`, a row system `R` and `g ∈ G`, a valid
chain `c` is fixed by `g` iff `c (τ i) = g • c i` for every layer `i`,
where `τ = layerAct n g` permutes the layers. By `Framework/Cycles.lean`:

  `|Fix(g)| = ∏ over the cycles O of τ of #{w ∈ R | g^|O| • w = w}`,

and with Burnside's lemma:

  `|X/G| · |G| = Σ_g ∏_O #{w ∈ R | g^|O| • w = w}`.

The number of orbits of `n`-layer chains is thus reduced, **for every
instance**, to two finite data: the cycle type of each `g ∈ G` on the
layers, and the number of valid rows fixed by each `g^L`. For JAM (`G = P × K`), `g = (p, v)`
reverses the layers (`⌊n/2⌋` cycles of length 2, plus one fixed layer
when `n` is odd), which yields the exponents `⌈n/2⌉`, `⌊n/2⌋` of the
Fixed-Point Table; this is the route to the Closed-Form Theorem for all `n`
(ROADMAP §A).

## Main definitions

- `fixedChainsEquiv`: valid chains fixed by `g` ≃ maps `Fin n → R`
  intertwining `τ` with `g • ·`.

## Main results

- **`card_fixed_chains`**: the product formula for `|Fix(g)|`.
- **`burnside_cycles`**: Burnside's lemma with the product formula
  plugged in.
- `ProductSpec.burnside_cycles`, …: the same results for a product spec,
  phrased with `g : P × K`.
- **`card_fixed_orbit_mul`**: for rows forming one orbit (one base row `b`),
  `#{valid rows fixed by g} · |Stab(b)| = #{x ∈ G : (x⁻¹ g x) • b = b}`.
  The row counts behind the profiles become a computation on the group and
  a single row, cheap enough for the kernel (`decide +kernel`) instead of
  `native_decide`.

## References

- [ADR-0016](../../docs/adr/0016-one-group-three-homomorphisms.md),
  [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
-/

@[expose] public section

namespace Strata.Framework

open Function

namespace RowSystem

variable {S : ColumnarSpec} {n : ℕ} (R : RowSystem S) (g : S.G)

/-- The valid chains fixed by `g` are the maps from the layers to
the valid rows that intertwine the layer permutation `layerAct n g` with
the action of `g` on rows. -/
def fixedChainsEquiv :
    {c : S.Chain n // c ∈ R.chains n ∧ g • c = c} ≃
      {d : Fin n → R // Semiconj d (S.layerAct n g) (fun w => g • w)} where
  toFun c := ⟨fun i => ⟨c.1.row i, c.2.1 i⟩, by
    intro i
    apply Subtype.ext
    rw [SubMulAction.val_smul]
    show c.1.row ((S.layerAct n g) i) = g • c.1.row i
    conv_lhs => rw [← c.2.2]
    rw [ColumnarSpec.row_smul]
    exact congrArg (fun i' => g • c.1.row i') (Equiv.symm_apply_apply _ i)⟩
  invFun d := ⟨ColumnarSpec.Chain.mk fun i => ((d.1 i : S.Row) : Fin S.r → S.A),
    fun i => (d.1 i).2, by
      apply ColumnarSpec.Chain.ext
      intro i j
      have h := congrArg Subtype.val (d.2 ((S.layerAct n g)⁻¹ i))
      rw [SubMulAction.val_smul, show (S.layerAct n g) ((S.layerAct n g)⁻¹ i) = i from
        Equiv.apply_symm_apply _ i] at h
      show (g • ((d.1 ((S.layerAct n g)⁻¹ i) : S.Row))) j = (d.1 i : S.Row) j
      rw [h]⟩
  left_inv c := by
    apply Subtype.ext
    apply ColumnarSpec.Chain.ext
    intro i j
    rfl
  right_inv d := by
    apply Subtype.ext
    funext i
    rfl

/-- **Fixed chains by cycles**: the number of valid `n`-layer chains fixed
by `g` is the product, over the cycles `O` of `g` on the layers,
of the number of valid rows fixed by `g ^ |O|`. -/
theorem card_fixed_chains :
    Nat.card {c : S.Chain n // c ∈ R.chains n ∧ g • c = c} =
      ∏ O : Cycles (S.layerAct n g),
        Nat.card {w : R // (g ^ minimalPeriod (S.layerAct n g)
          (cycleRep (S.layerAct n g) O)) • w = w} := by
  rw [Nat.card_congr (fixedChainsEquiv R g), card_semiconj]
  congr 1
  funext O
  rw [smul_iterate]

/-- The number of valid chains fixed by `g` is the number of maps from the
layers to the valid rows intertwining `layerAct n g.2` with `g • ·`. -/
lemma card_fixed_chains_eq_semiconj :
    Nat.card {c : S.Chain n // c ∈ R.chains n ∧ g • c = c} =
      Nat.card {d : Fin n → R // Semiconj d (S.layerAct n g) (fun w => g • w)} :=
  Nat.card_congr (fixedChainsEquiv R g)

/-- Fixed points of `g` in the valid chains, seen inside the `SubMulAction`
or as chains satisfying two conditions. -/
lemma natCard_fixed_subtype :
    Nat.card {x : R.chains n // g • x = x} =
      Nat.card {c : S.Chain n // c ∈ R.chains n ∧ g • c = c} :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      invFun := fun c => ⟨⟨c.1, c.2.1⟩, Subtype.ext c.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Burnside's lemma for the valid chains of any columnar `G`-set**:
`|X_k / G| · |G| = Σ_g |Fix(g)|`. -/
theorem burnside_fixed [Finite S.A] [Fintype S.G] :
    Nat.card (Quotient (MulAction.orbitRel (S.G) (R.chains n))) * Nat.card (S.G) =
      ∑ g : S.G, Nat.card {c : S.Chain n // c ∈ R.chains n ∧ g • c = c} := by
  classical
  let _ : Fintype S.A := Fintype.ofFinite _
  let _ : Fintype (R.chains n) := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel (S.G) (R.chains n))) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact natCard_fixed_subtype R g

/-- **Burnside's lemma for any columnar `G`-set**, with the cycle formula:
`|X_k / G| · |G| = Σ_g ∏_O #{w ∈ R | g^|O| • w = w}`. -/
theorem burnside_cycles [Finite S.A] [Fintype S.G] :
    Nat.card (Quotient (MulAction.orbitRel (S.G) (R.chains n))) * Nat.card (S.G) =
      ∑ g : S.G, ∏ O : Cycles (S.layerAct n g),
        Nat.card {w : R // (g ^ minimalPeriod (S.layerAct n g)
          (cycleRep (S.layerAct n g) O)) • w = w} := by
  rw [burnside_fixed]
  exact Finset.sum_congr rfl fun g _ => card_fixed_chains R g

/-! ## Fixed rows of one orbit, counted on the group -/

section Orbit

variable [Fintype S.A] [DecidableEq S.A] [Fintype S.G] [DecidablePred (· ∈ R)]

/-- **Fixed rows of one orbit, counted on the group.** If the valid rows are
the orbit of a base row `b`, the rows fixed by `g`, times the size of the
stabilizer of `b`, are the `x ∈ G` with `(x⁻¹ g x) • b = b`: the map
`x ↦ x • b` sends these `x` onto the fixed rows, with fibres of size
`|Stab(b)|`. -/
theorem card_fixed_orbit_mul (b : S.Row) (hR : ∀ w, w ∈ R ↔ ∃ x : S.G, x • b = w) :
    (Finset.univ.filter fun w : S.Row => w ∈ R ∧ g • w = w).card *
      (Finset.univ.filter fun x : S.G => x • b = b).card =
    (Finset.univ.filter fun x : S.G => (x⁻¹ * g * x) • b = b).card := by
  have key : ∀ x : S.G, (x⁻¹ * g * x) • b = b ↔ g • (x • b) = x • b := by
    intro x
    rw [mul_smul, mul_smul, inv_smul_eq_iff, eq_comm]
  have hmaps : ∀ x ∈ Finset.univ.filter fun x : S.G => (x⁻¹ * g * x) • b = b,
      x • b ∈ Finset.univ.filter fun w : S.Row => w ∈ R ∧ g • w = w := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨(hR _).2 ⟨x, rfl⟩, (key x).1 hx⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨⟨x₀, hx₀⟩, hgw⟩ := And.intro ((hR w).1 hw.1) hw.2
  refine Finset.card_nbij' (fun y => x₀ * y) (fun x => x₀⁻¹ * x) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    have hyb : (x₀ * y) • b = w := by rw [mul_smul, hy, hx₀]
    exact ⟨(key _).2 (by rw [hyb, hgw]), hyb⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [mul_smul, hx.2, ← hx₀, inv_smul_smul]
  · intro y _
    simp
  · intro x _
    simp

/-- **Rows fixed by a set of elements, for one orbit, counted on the group.**
The version of `card_fixed_orbit_mul` for every element of a finite set `U`
at once (marks of subgroups): the valid rows fixed by all of `U`, times
`|Stab(b)|`, are the `x ∈ G` with `(x⁻¹ h x) • b = b` for all `h ∈ U`. -/
theorem card_fixedSet_orbit_mul [DecidableEq S.G] (U : Finset (S.G))
    (b : S.Row) (hR : ∀ w, w ∈ R ↔ ∃ x : S.G, x • b = w) :
    (Finset.univ.filter fun w : S.Row => w ∈ R ∧ ∀ h ∈ U, h • w = w).card *
      (Finset.univ.filter fun x : S.G => x • b = b).card =
    (Finset.univ.filter fun x : S.G => ∀ h ∈ U, (x⁻¹ * h * x) • b = b).card := by
  have key : ∀ x : S.G,
      (∀ h ∈ U, (x⁻¹ * h * x) • b = b) ↔ ∀ h ∈ U, h • (x • b) = x • b := by
    intro x
    refine forall₂_congr fun h _ => ?_
    rw [mul_smul, mul_smul, inv_smul_eq_iff, eq_comm]
  have hmaps : ∀ x ∈ Finset.univ.filter fun x : S.G => ∀ h ∈ U, (x⁻¹ * h * x) • b = b,
      x • b ∈ Finset.univ.filter fun w : S.Row => w ∈ R ∧ ∀ h ∈ U, h • w = w := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨(hR _).2 ⟨x, rfl⟩, (key x).1 hx⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨⟨x₀, hx₀⟩, hgw⟩ := And.intro ((hR w).1 hw.1) hw.2
  refine Finset.card_nbij' (fun y => x₀ * y) (fun x => x₀⁻¹ * x) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    have hyb : (x₀ * y) • b = w := by rw [mul_smul, hy, hx₀]
    exact ⟨(key _).2 (by rw [hyb]; exact hgw), hyb⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [mul_smul, hx.2, ← hx₀, inv_smul_smul]
  · intro y _
    simp
  · intro x _
    simp

end Orbit

end RowSystem

/-! ## Product specs

The results above for a product spec, stated with `g : S.P × S.K` and the
layer action of `g.2`, so that they rewrite goals phrased that way. Each is
the general result for `S.toSpec`. -/

namespace ProductSpec

variable {S : ProductSpec} {n : ℕ} (R : RowSystem S) (g : S.P × S.K)

lemma card_fixed_chains_eq_semiconj :
    Nat.card {c : S.Chain n // c ∈ R.chains n ∧ g • c = c} =
      Nat.card {d : Fin n → R // Semiconj d (S.layerAct n g.2) (fun w => g • w)} :=
  RowSystem.card_fixed_chains_eq_semiconj R g

theorem card_fixed_chains :
    Nat.card {c : S.Chain n // c ∈ R.chains n ∧ g • c = c} =
      ∏ O : Cycles (S.layerAct n g.2),
        Nat.card {w : R // (g ^ minimalPeriod (S.layerAct n g.2)
          (cycleRep (S.layerAct n g.2) O)) • w = w} :=
  RowSystem.card_fixed_chains R g

lemma natCard_fixed_subtype :
    Nat.card {x : R.chains n // g • x = x} =
      Nat.card {c : S.Chain n // c ∈ R.chains n ∧ g • c = c} :=
  RowSystem.natCard_fixed_subtype R g

theorem burnside_fixed [Finite S.A] [Fintype S.P] [Fintype S.K] :
    Nat.card (Quotient (MulAction.orbitRel (S.P × S.K) (R.chains n))) * Nat.card (S.P × S.K) =
      ∑ g : S.P × S.K, Nat.card {c : S.Chain n // c ∈ R.chains n ∧ g • c = c} :=
  RowSystem.burnside_fixed R

theorem burnside_cycles [Finite S.A] [Fintype S.P] [Fintype S.K] :
    Nat.card (Quotient (MulAction.orbitRel (S.P × S.K) (R.chains n))) * Nat.card (S.P × S.K) =
      ∑ g : S.P × S.K, ∏ O : Cycles (S.layerAct n g.2),
        Nat.card {w : R // (g ^ minimalPeriod (S.layerAct n g.2)
          (cycleRep (S.layerAct n g.2) O)) • w = w} :=
  RowSystem.burnside_cycles R

end ProductSpec

end Strata.Framework
