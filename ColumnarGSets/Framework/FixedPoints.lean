module

public import ColumnarGSets.Framework.Cycles
public import ColumnarGSets.Framework.Spec
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# FixedPoints: fixed chains by cycles, and Burnside for any columnar `G`-set

For a columnar spec `S`, a row system `R` and `g = (p, t) ∈ G`, a valid
chain `c` is fixed by `g` iff `c (τ i) = g • c i` for every layer `i`,
where `τ = layerAct k t` permutes the layers. By `Framework/Cycles.lean`:

  `|Fix(g)| = ∏ over the cycles O of τ of #{w ∈ R | g^|O| • w = w}`,

and with Burnside's lemma:

  `|X/G| · |G| = Σ_g ∏_O #{w ∈ R | g^|O| • w = w}`.

The number of orbits of `k`-layer chains is thus reduced, **for every
instance**, to two finite data: the cycle type of each `t ∈ K` on the
layers, and the number of valid rows fixed by each `g^L`. For JAM, `t = v`
reverses the layers (`⌊k/2⌋` cycles of length 2, plus one fixed layer
when `k` is odd), which yields the exponents `⌈k/2⌉`, `⌊k/2⌋` of the
paper's `tab:fixed`; this is the route to Theorem 5.7 for all `k`
(ROADMAP §A).

## Main definitions

- `fixedChainsEquiv`: valid chains fixed by `g` ≃ maps `Fin k → R`
  intertwining `τ` with `g • ·`.

## Main results

- **`card_fixed_chains`**: the product formula for `|Fix(g)|`.
- **`burnside_cycles`**: Burnside's lemma with the product formula
  plugged in.
- **`card_fixed_orbit_mul`**: for rows forming one orbit (one base row `b`),
  `#{valid rows fixed by g} · |Stab(b)| = #{x ∈ G : (x⁻¹ g x) • b = b}`.
  The row counts behind the profiles become a computation on the group and
  a single row, cheap enough for the kernel (`decide +kernel`) instead of
  `native_decide`.

## References

- Paper §5, Lemma 5.2 (Burnside), `lem:fixed`, `tab:fixed`, Thm 5.7.
- [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
-/

@[expose] public section

namespace ColumnarGSets.Framework

open Function

namespace RowSystem

variable {S : ColumnarSpec} {k : ℕ} (R : RowSystem S) (g : S.P × S.K)

/-- The valid chains fixed by `g = (p, t)` are the maps from the layers to
the valid rows that intertwine the layer permutation `layerAct k t` with
the action of `g` on rows. -/
def fixedChainsEquiv :
    {c : S.Chain k // c ∈ R.chains k ∧ g • c = c} ≃
      {d : Fin k → R // Semiconj d (S.layerAct k g.2) (fun w => g • w)} where
  toFun c := ⟨fun i => ⟨c.1.row i, c.2.1 i⟩, by
    intro i
    apply Subtype.ext
    rw [SubMulAction.val_smul]
    show c.1.row ((S.layerAct k g.2) i) = g • c.1.row i
    conv_lhs => rw [← c.2.2]
    rw [ColumnarSpec.row_smul]
    exact congrArg (fun i' => g • c.1.row i') (Equiv.symm_apply_apply _ i)⟩
  invFun d := ⟨ColumnarSpec.Chain.mk fun i => ((d.1 i : S.Row) : Fin S.r → S.A),
    fun i => (d.1 i).2, by
      apply ColumnarSpec.Chain.ext
      intro i j
      have h := congrArg Subtype.val (d.2 ((S.layerAct k g.2)⁻¹ i))
      rw [SubMulAction.val_smul, show (S.layerAct k g.2) ((S.layerAct k g.2)⁻¹ i) = i from
        Equiv.apply_symm_apply _ i] at h
      show (g • ((d.1 ((S.layerAct k g.2)⁻¹ i) : S.Row))) j = (d.1 i : S.Row) j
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

/-- **Fixed chains by cycles**: the number of valid `k`-layer chains fixed
by `g = (p, t)` is the product, over the cycles `O` of `t` on the layers,
of the number of valid rows fixed by `g ^ |O|`. -/
theorem card_fixed_chains :
    Nat.card {c : S.Chain k // c ∈ R.chains k ∧ g • c = c} =
      ∏ O : Cycles (S.layerAct k g.2),
        Nat.card {w : R // (g ^ minimalPeriod (S.layerAct k g.2)
          (cycleRep (S.layerAct k g.2) O)) • w = w} := by
  rw [Nat.card_congr (fixedChainsEquiv R g), card_semiconj]
  congr 1
  funext O
  rw [smul_iterate]

/-- The number of valid chains fixed by `g` is the number of maps from the
layers to the valid rows intertwining `layerAct k g.2` with `g • ·`. -/
lemma card_fixed_chains_eq_semiconj :
    Nat.card {c : S.Chain k // c ∈ R.chains k ∧ g • c = c} =
      Nat.card {d : Fin k → R // Semiconj d (S.layerAct k g.2) (fun w => g • w)} :=
  Nat.card_congr (fixedChainsEquiv R g)

/-- Fixed points of `g` in the valid chains, seen inside the `SubMulAction`
or as chains satisfying two conditions. -/
lemma natCard_fixed_subtype :
    Nat.card {x : R.chains k // g • x = x} =
      Nat.card {c : S.Chain k // c ∈ R.chains k ∧ g • c = c} :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      invFun := fun c => ⟨⟨c.1, c.2.1⟩, Subtype.ext c.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Burnside's lemma for the valid chains of any columnar `G`-set**:
`|X_k / G| · |G| = Σ_g |Fix(g)|`. -/
theorem burnside_fixed [Finite S.A] [Fintype S.P] [Fintype S.K] :
    Nat.card (Quotient (MulAction.orbitRel (S.P × S.K) (R.chains k))) * Nat.card (S.P × S.K) =
      ∑ g : S.P × S.K, Nat.card {c : S.Chain k // c ∈ R.chains k ∧ g • c = c} := by
  classical
  let _ : Fintype S.A := Fintype.ofFinite _
  let _ : Fintype (R.chains k) := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel (S.P × S.K) (R.chains k))) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact natCard_fixed_subtype R g

/-- **Burnside's lemma for any columnar `G`-set**, with the cycle formula:
`|X_k / G| · |G| = Σ_g ∏_O #{w ∈ R | g^|O| • w = w}`. -/
theorem burnside_cycles [Finite S.A] [Fintype S.P] [Fintype S.K] :
    Nat.card (Quotient (MulAction.orbitRel (S.P × S.K) (R.chains k))) * Nat.card (S.P × S.K) =
      ∑ g : S.P × S.K, ∏ O : Cycles (S.layerAct k g.2),
        Nat.card {w : R // (g ^ minimalPeriod (S.layerAct k g.2)
          (cycleRep (S.layerAct k g.2) O)) • w = w} := by
  rw [burnside_fixed]
  exact Finset.sum_congr rfl fun g _ => card_fixed_chains R g

/-! ## Fixed rows of one orbit, counted on the group -/

section Orbit

variable [Fintype S.A] [DecidableEq S.A] [Fintype S.P] [Fintype S.K] [DecidablePred (· ∈ R)]

/-- **Fixed rows of one orbit, counted on the group.** If the valid rows are
the orbit of a base row `b`, the rows fixed by `g`, times the size of the
stabilizer of `b`, are the `x ∈ G` with `(x⁻¹ g x) • b = b`: the map
`x ↦ x • b` sends these `x` onto the fixed rows, with fibres of size
`|Stab(b)|`. -/
theorem card_fixed_orbit_mul (b : S.Row) (hR : ∀ w, w ∈ R ↔ ∃ x : S.P × S.K, x • b = w) :
    (Finset.univ.filter fun w : S.Row => w ∈ R ∧ g • w = w).card *
      (Finset.univ.filter fun x : S.P × S.K => x • b = b).card =
    (Finset.univ.filter fun x : S.P × S.K => (x⁻¹ * g * x) • b = b).card := by
  have key : ∀ x : S.P × S.K, (x⁻¹ * g * x) • b = b ↔ g • (x • b) = x • b := by
    intro x
    rw [mul_smul, mul_smul, inv_smul_eq_iff, eq_comm]
  have hmaps : ∀ x ∈ Finset.univ.filter fun x : S.P × S.K => (x⁻¹ * g * x) • b = b,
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
theorem card_fixedSet_orbit_mul [DecidableEq S.P] [DecidableEq S.K] (U : Finset (S.P × S.K))
    (b : S.Row) (hR : ∀ w, w ∈ R ↔ ∃ x : S.P × S.K, x • b = w) :
    (Finset.univ.filter fun w : S.Row => w ∈ R ∧ ∀ h ∈ U, h • w = w).card *
      (Finset.univ.filter fun x : S.P × S.K => x • b = b).card =
    (Finset.univ.filter fun x : S.P × S.K => ∀ h ∈ U, (x⁻¹ * h * x) • b = b).card := by
  have key : ∀ x : S.P × S.K,
      (∀ h ∈ U, (x⁻¹ * h * x) • b = b) ↔ ∀ h ∈ U, h • (x • b) = x • b := by
    intro x
    refine forall₂_congr fun h _ => ?_
    rw [mul_smul, mul_smul, inv_smul_eq_iff, eq_comm]
  have hmaps : ∀ x ∈ Finset.univ.filter fun x : S.P × S.K => ∀ h ∈ U, (x⁻¹ * h * x) • b = b,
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

end ColumnarGSets.Framework
