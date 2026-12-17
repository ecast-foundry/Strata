module

public import Strata.Framework.Flip
public import Strata.Framework.HalfWalks

/-!
# Constraints between adjacent layers

A relation `A` on rows says which row may lie directly on top of which.
The **constrained chains** of `R` (`RowSystem.chainsAdj`) are the valid
chains whose consecutive rows satisfy `A`. On a flip spec (`IsFlip ε`) they
form a sub-`G`-set when `A` is compatible with the group
(`IsAdjInvariant`): an element that keeps the layers keeps `A`, one that
reverses them reverses it.

Fixed points are walks (ADR-0019, phase 1):

- `ε g = 1`: walks of length `n − 1` in the graph of `A` on the rows fixed
  by `g` (`card_fixed_adj_keep`);
- `ε g ≠ 1`: the lower half, a walk in the rows fixed by `g²`, ending at a
  row `y` with `A y (g • y)` (`n` even, `card_fixed_adj_rev_even`) or at a
  row fixed by `g` (`n` odd, `card_fixed_adj_rev_odd`).

For the relation "adjacent rows differ" the walks are counted in closed
form from the two numbers `a = |Fix(g)|` and `b = |Fix(g²)|` already used
for free stacks (`card_fixed_ne`, `burnside_ne`):

- keep: `a (a − 1)ⁿ⁻¹`;
- reverse, `n = 2m`: `(b − a)(b − 1)ᵐ⁻¹`; `n = 2m + 1`: `a (b − 1)ᵐ`.

## Main definitions

- `IsAdjInvariant ε A`, `RowSystem.chainsAdj R A hA hε n`, `neTerm`,
  `FlipSpec.chainsNe`.

## Main results

- `card_fixed_adj_keep`, `card_fixed_adj_rev_even`, `card_fixed_adj_rev_odd`.
- **`burnside_adj`**: Burnside's lemma for constrained chains.
- **`card_fixed_ne`**, **`burnside_ne`**: adjacent rows differ.
- **`FlipSpec.burnside_ne`**: the same on a flip spec, by profiles.

## References

- [ADR-0019](../../docs/adr/0019-adjacency-constraints-transfer-matrices.md).
-/

@[expose] public section

namespace Strata.Framework

open Function

namespace ColumnarSpec

variable {S : ColumnarSpec} (ε : S.G →* Multiplicative (ZMod 2))

/-- `A` is **compatible with the group**: an element that keeps the layers
keeps `A`, one that reverses them reverses it. -/
def IsAdjInvariant (A : S.Row → S.Row → Prop) : Prop :=
  ∀ g x y, A x y → if ε g = 1 then A (g • x) (g • y) else A (g • y) (g • x)

/-- "Adjacent rows differ" is compatible with every group. -/
lemma isAdjInvariant_ne : IsAdjInvariant ε (fun x y : S.Row => x ≠ y) := fun g x y h => by
  split_ifs
  · exact fun e => h ((smul_left_cancel_iff g).mp e)
  · exact fun e => h ((smul_left_cancel_iff g).mp e).symm

end ColumnarSpec

namespace RowSystem

open ColumnarSpec

variable {S : ColumnarSpec} {ε : S.G →* Multiplicative (ZMod 2)} (R : RowSystem S)
  (A : S.Row → S.Row → Prop)

/-- The **constrained chains**: valid chains whose consecutive rows satisfy
`A`. -/
def chainsAdj (hA : IsAdjInvariant ε A) (hε : S.IsFlip ε) (n : ℕ) :
    SubMulAction S.G (S.Chain n) where
  carrier := {c | c ∈ R.chains n ∧ Chained A c.row}
  smul_mem' g c hc := by
    refine ⟨(R.chains n).smul_mem g hc.1, fun i j hij => ?_⟩
    rw [row_smul, row_smul]
    have h := hA g
    by_cases hg : ε g = 1
    · rw [hε.layerAct_of_eq_one hg]
      simp only [hg, ↓reduceIte] at h
      exact h _ _ (hc.2 i j hij)
    · rw [hε.layerAct_of_ne_one hg]
      simp only [hg, ↓reduceIte] at h
      simp only [Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply]
      exact h _ _ (hc.2 _ _ (by simp only [Fin.val_rev]; omega))

/-- `A` on the valid rows. -/
abbrev adjR : R → R → Prop := fun x y => A x.1 y.1

variable {A} (hA : IsAdjInvariant ε A) (hε : S.IsFlip ε)

lemma mem_chainsAdj {n : ℕ} (c : S.Chain n) :
    c ∈ R.chainsAdj A hA hε n ↔ c ∈ R.chains n ∧ Chained A c.row := Iff.rfl

/-- The constrained chains fixed by `g` are the chained maps from the layers
to the valid rows intertwining `layerAct n g` with `g • ·`. -/
def fixedAdjEquiv (n : ℕ) (g : S.G) :
    {c : S.Chain n // c ∈ R.chainsAdj A hA hε n ∧ g • c = c} ≃
      {d : Fin n → R // Semiconj d (S.layerAct n g) (fun w => g • w) ∧ Chained (adjR R A) d} where
  toFun c := ⟨(fixedChainsEquiv R g ⟨c.1, c.2.1.1, c.2.2⟩).1,
    (fixedChainsEquiv R g ⟨c.1, c.2.1.1, c.2.2⟩).2, c.2.1.2⟩
  invFun d := ⟨((fixedChainsEquiv R g).symm ⟨d.1, d.2.1⟩).1,
    ⟨((fixedChainsEquiv R g).symm ⟨d.1, d.2.1⟩).2.1, d.2.2⟩,
    ((fixedChainsEquiv R g).symm ⟨d.1, d.2.1⟩).2.2⟩
  left_inv c := by
    apply Subtype.ext
    exact (congrArg Subtype.val ((fixedChainsEquiv R g).symm_apply_apply ⟨c.1, c.2.1.1, c.2.2⟩) :)
  right_inv d := by
    apply Subtype.ext
    exact (congrArg Subtype.val ((fixedChainsEquiv R g).apply_symm_apply ⟨d.1, d.2.1⟩) :)

/-- **Burnside's lemma for constrained chains.** -/
theorem burnside_adj [Finite S.A] [Fintype S.G] (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel S.G (R.chainsAdj A hA hε n))) * Nat.card S.G =
      ∑ g : S.G, Nat.card {c : S.Chain n // c ∈ R.chainsAdj A hA hε n ∧ g • c = c} := by
  classical
  let _ : Fintype S.A := Fintype.ofFinite _
  let _ : Fintype (R.chainsAdj A hA hε n) := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel S.G (R.chainsAdj A hA hε n))) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      invFun := fun c => ⟨⟨c.1, c.2.1⟩, Subtype.ext c.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ## Fixed points as walks -/

section Walks

open Classical

variable [Finite S.A]

/-- **Keeping the layers**: walks of length `m` in the graph of `A` on the
valid rows fixed by `g`. -/
theorem card_fixed_adj_keep (m : ℕ) (g : S.G) (hg : ε g = 1) :
    letI : Fintype S.A := Fintype.ofFinite _
    Nat.card {c : S.Chain (m + 1) // c ∈ R.chainsAdj A hA hε (m + 1) ∧ g • c = c} =
      ∑ x : {w : R // g • w = w}, walksTo (fun a b => adjR R A a.1 b.1) (fun _ => True) m x := by
  let _ : Fintype S.A := Fintype.ofFinite _
  rw [Nat.card_congr (fixedAdjEquiv R hA hε (m + 1) g), hε.layerAct_of_eq_one hg,
    Nat.card_congr (keepEquiv (m + 1)), ← card_chained, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩)

omit [Finite S.A] in
lemma ne_one_rev (hA : IsAdjInvariant ε A) (g : S.G) (hg : ε g ≠ 1) (x y : R) :
    adjR R A x y → adjR R A (g • y) (g • x) := by
  have h := hA g x.1 y.1
  simp only [hg, ↓reduceIte] at h
  exact h

/-- **Reversing the layers, even length `2 (m + 1)`**: walks of length `m`
in the rows fixed by `g²` ending at a row `y` with `A y (g • y)`. -/
theorem card_fixed_adj_rev_even (m : ℕ) (g : S.G) (hg : ε g ≠ 1) :
    letI : Fintype S.A := Fintype.ofFinite _
    Nat.card {c : S.Chain (2 * (m + 1)) //
        c ∈ R.chainsAdj A hA hε (2 * (m + 1)) ∧ g • c = c} =
      ∑ x : Fix2 (fun w : R => g • w), walksTo (B2 _ (adjR R A))
        (fun y => adjR R A y.1 (g • y.1)) m x := by
  let _ : Fintype S.A := Fintype.ofFinite _
  rw [Nat.card_congr (fixedAdjEquiv R hA hε _ g), hε.layerAct_of_ne_one hg,
    Nat.card_congr (revHalfEven (ne_one_rev R hA g hg) (m + 1)), ← card_chained,
    Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right fun _ =>
    ⟨fun h => h (Nat.succ_pos m), fun h _ => h⟩)

/-- **Reversing the layers, odd length `2h + 1`**: walks of length `h` in
the rows fixed by `g²` ending at a row fixed by `g`. -/
theorem card_fixed_adj_rev_odd (h : ℕ) (g : S.G) (hg : ε g ≠ 1) :
    letI : Fintype S.A := Fintype.ofFinite _
    Nat.card {c : S.Chain (2 * h + 1) // c ∈ R.chainsAdj A hA hε (2 * h + 1) ∧ g • c = c} =
      ∑ x : Fix2 (fun w : R => g • w), walksTo (B2 _ (adjR R A))
        (fun y => g • y.1 = y.1) h x := by
  let _ : Fintype S.A := Fintype.ofFinite _
  rw [Nat.card_congr (fixedAdjEquiv R hA hε _ g), hε.layerAct_of_ne_one hg,
    Nat.card_congr (revHalfOdd (ne_one_rev R hA g hg) h), ← card_chained,
    Nat.card_eq_fintype_card]

end Walks

/-! ## Adjacent rows differ -/

/-- The fixed-point count for "adjacent rows differ", stacks of `n + 1`
layers, from `keep` (`ε g = 1`), `a = |Fix(g)|` and `b = |Fix(g²)|`. -/
def neTerm (n : ℕ) (keep : Bool) (a b : ℕ) : ℕ :=
  if keep then a * (a - 1) ^ n
  else if n % 2 = 1 then (b - a) * (b - 1) ^ (n / 2) else a * (b - 1) ^ (n / 2)

section Ne

open Classical

variable [Finite S.A]

omit [Finite S.A] in
lemma card_fix2 (g : S.G) :
    Nat.card (Fix2 (fun w : R => g • w)) = Nat.card {w : R // (g * g) • w = w} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun w => by rw [mul_smul])

omit [Finite S.A] in
lemma card_fix2_fixed (g : S.G) :
    Nat.card {y : Fix2 (fun w : R => g • w) // g • y.1 = y.1} = Nat.card {w : R // g • w = w} :=
  Nat.card_congr
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun w => ⟨⟨w.1, by show g • g • w.1 = w.1; rw [w.2, w.2]⟩, w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (hne : ∀ x y, A x y ↔ x ≠ y)
include hne

omit [Finite S.A] in
lemma adjR_iff (x y : R) : adjR R A x y ↔ x ≠ y := by
  show A x.1 y.1 ↔ _
  rw [hne, Ne, Ne, Subtype.ext_iff]

omit [Finite S.A] in
lemma b2_iff (g : S.G) (x y : Fix2 (fun w : R => g • w)) : B2 _ (adjR R A) x y ↔ x ≠ y := by
  show adjR R A x.1 y.1 ↔ _
  rw [adjR_iff R hne, Ne, Ne, Subtype.ext_iff (a1 := x)]

/-- **Fixed points when adjacent rows differ**, stacks of `n + 1` layers. -/
theorem card_fixed_ne (n : ℕ) (g : S.G) :
    Nat.card {c : S.Chain (n + 1) // c ∈ R.chainsAdj A hA hε (n + 1) ∧ g • c = c} =
      neTerm n (decide (ε g = 1)) (Nat.card {w : R // g • w = w})
        (Nat.card {w : R // (g * g) • w = w}) := by
  let _ : Fintype S.A := Fintype.ofFinite _
  unfold neTerm
  by_cases hg : ε g = 1
  · rw [card_fixed_adj_keep R hA hε n g hg, sum_walksTo_of_ne _ _ (fun x y => by
      simp only [adjR_iff R hne, ne_eq, Subtype.ext_iff])]
    simp [hg, Nat.card_eq_fintype_card]
  · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · -- `n + 1 = 2m + 1`: odd length
      rw [ite_eq_right_of_eq_false _ _ (by simp), card_fixed_adj_rev_odd R hA hε m g hg,
        sum_walksTo_of_ne _ _ (b2_iff R hne g), ← card_fix2, ← card_fix2_fixed,
        show 2 * m / 2 = m by omega]
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    · -- `n + 1 = 2 (m + 1)`: even length
      rw [ite_eq_left_of_eq_true _ _ (by simp), show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        card_fixed_adj_rev_even R hA hε m g hg, sum_walksTo_of_ne _ _ (b2_iff R hne g),
        ← card_fix2, ← card_fix2_fixed, show (2 * m + 1) / 2 = m by omega]
      congr 1
      have hf : ∀ y : Fix2 (fun w : R => g • w), ¬ adjR R A y.1 (g • y.1) ↔ g • y.1 = y.1 := by
        intro y
        rw [adjR_iff R hne, not_not, eq_comm]
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fix2 (fun w : R => g • w))))
        (fun y => adjR R A y.1 (g • y.1))
      rw [Finset.filter_congr (fun y _ => hf y), Finset.card_univ] at h1
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype (p := fun y : Fix2 (fun w : R => g • w) => g • y.1 = y.1)]
      omega
      rw [Nat.card_eq_fintype_card]

/-- **Burnside's lemma when adjacent rows differ**:
`|X_{n+1} / G| · |G| = Σ_g neTerm n [ε g = 1] |Fix(g)| |Fix(g²)|`. -/
theorem burnside_ne [Fintype S.G] (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel S.G (R.chainsAdj A hA hε (n + 1)))) * Nat.card S.G =
      ∑ g : S.G, neTerm n (decide (ε g = 1)) (Nat.card {w : R // g • w = w})
        (Nat.card {w : R // (g * g) • w = w}) := by
  rw [burnside_adj]
  exact Finset.sum_congr rfl fun g _ => card_fixed_ne R hA hε hne n g

end Ne

end RowSystem

/-! ## Flip specs -/

namespace FlipSpec

variable (F : FlipSpec) [Fintype F.A] [DecidableEq F.A] (R : RowSystem F.toSpec)
  [DecidablePred (· ∈ R)]

/-- The stacks of `n` layers of a flip spec whose adjacent rows differ. -/
abbrev chainsNe (n : ℕ) : SubMulAction F.G (F.toSpec.toSpec.Chain n) :=
  RowSystem.chainsAdj R (fun x y => x ≠ y) (ColumnarSpec.isAdjInvariant_ne _) F.isFlip n

/-- **Adjacent rows differ, on a flip spec**: `|X_{n+1}^≠ / G| · |G|` is the
sum of `neTerm n` over the profiles `([g keeps the layers], |Fix(g)|,
|Fix(g²)|)` of the group elements. -/
theorem burnside_ne [Fintype F.P] (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel F.G (F.chainsNe R (n + 1)))) * (2 * Nat.card F.P) =
      (((Finset.univ : Finset F.G).val.map (ColumnarSpec.profile F.eps R)).map
        fun x => RowSystem.neTerm n x.1 x.2.1 x.2.2).sum := by
  rw [← card_G, RowSystem.burnside_ne R _ F.isFlip (fun _ _ => Iff.rfl), Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun g _ => ?_)
  simp only [Function.comp_apply, ColumnarSpec.profile, ColumnarSpec.natCard_fixRows]

end FlipSpec

end Strata.Framework
