module

public import ColumnarGSets.Framework.Flip
public import ColumnarGSets.Alphabets.Equivalence
public import ColumnarGSets.Alphabets.SubgroupMarks

/-!
# Isomorphism tests for two options of one flip spec

Two row systems `R`, `R'` of the same flip spec give two `G`-sets of chains
`X_n`, `X'_n`. This file turns finite facts about single rows into
statements about chains for every number of layers:

- **Not isomorphic for `n ≥ 1`**: some `g` that keeps the layers fixes rows
  of `R` and no row of `R'` (it then fixes `aⁿ > 0` chains on one side and
  none on the other).
- **Not isomorphic for odd `n`**: some `g` that reverses the layers fixes
  rows of `R` (and `g²` too) and no row of `R'` (the middle layer of an odd
  stack must be fixed by `g`).
- **Isomorphic for even `n`**: if every non-identity element that keeps
  the layers fixes no row of either system and `|R| = |R'|`, then all marks
  coincide for even `n` (layers pair up), and Lemma 4.5 gives an
  isomorphism. This is the mechanism of the BPL/BU dichotomy
  (`Instances/JAM/Dichotomy.lean`), here for any flip spec.

## Main results

- `not_chainsEquiv_of_keep`, `not_chainsEquiv_of_rev`.
- `rowMark_eq_of_free`, `chainMark_eq_of_free`.
- **`chainsEquiv_iff_even_of_free`**: the dichotomy "isomorphic iff `n` is
  even", from finite row data.
- **`mark_chains_eq_flipChainMark`**: the mark of any subgroup `H` (given by
  the finite set `U` of its elements) on the `n`-layer chains, for every
  `n`, from the row triple `(H keeps the layers?, β_R(H), β_R(H ∩ G⁺))`. The
  generic form of `Instances/JAM/ChainMarks.lean`.

## References

- Paper Prop. 5.10 (`prop:bplbu`), Lemma 4.5.
-/

@[expose] public section

namespace ColumnarGSets.Alphabets

open ColumnarGSets.Framework

variable {F : FlipSpec} [Fintype F.A] [DecidableEq F.A]
  {R R' : RowSystem F.toSpec} [DecidablePred (· ∈ R)] [DecidablePred (· ∈ R')]

/-! ## Obstructions -/

/-- **Not isomorphic for `n ≥ 1`**: `g` keeps the layers, fixes some row of
`R` and no row of `R'`. -/
theorem not_chainsEquiv_of_keep (g : F.G) (hg : g.2 = 1) (h1 : F.fixRows R g ≠ 0)
    (h2 : F.fixRows R' g = 0) (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ e : R.chains n ≃ R'.chains n, IsEquivariant (G := F.G) e := by
  rintro ⟨e, he⟩
  have h := natCard_fixed_eq he g
  rw [F.natCard_fixed_chains R n g, F.natCard_fixed_chains R' n g] at h
  simp only [FlipSpec.fixCount, hg, ite_true, h2, zero_pow (by omega : n ≠ 0)] at h
  exact pow_ne_zero n h1 h

/-- **Not isomorphic for odd `n`**: `g` reverses the layers, `g` and `g²`
fix some row of `R`, and `g` fixes no row of `R'`. -/
theorem not_chainsEquiv_of_rev (g : F.G) (hg : g.2 ≠ 1) (h1 : F.fixRows R g ≠ 0)
    (h1' : F.fixRows R (g * g) ≠ 0) (h2 : F.fixRows R' g = 0) (n : ℕ) (hn : n % 2 = 1) :
    ¬ ∃ e : R.chains n ≃ R'.chains n, IsEquivariant (G := F.G) e := by
  rintro ⟨e, he⟩
  have h := natCard_fixed_eq he g
  rw [F.natCard_fixed_chains R n g, F.natCard_fixed_chains R' n g] at h
  simp only [FlipSpec.fixCount, hg, ite_false, hn, pow_one, h2, mul_zero] at h
  exact mul_ne_zero (pow_ne_zero _ h1') h1 h

/-! ## Equal marks for even `n` -/

/-- `R` is *free*: no element other than `1` that keeps the layers fixes a
valid row. -/
def FreeRows (F : FlipSpec) [Fintype F.A] [DecidableEq F.A] (R : RowSystem F.toSpec)
    [DecidablePred (· ∈ R)] : Prop :=
  ∀ g : F.G, g.2 = 1 → g ≠ 1 → F.fixRows R g = 0

/-- Two free row systems of the same size have the same marks on every
subgroup that keeps the layers. -/
theorem rowMark_eq_of_free (hR : FreeRows F R) (hR' : FreeRows F R')
    (hc : Nat.card R = Nat.card R') (L : Subgroup F.G) (hL : ∀ h ∈ L, h.2 = 1) :
    mark L R = mark L R' := by
  by_cases hex : ∃ g ∈ L, g ≠ 1
  · obtain ⟨g, hg, hne⟩ := hex
    rw [mark_eq_zero_of_mem hg ((F.natCard_fixRows R g).trans (hR g (hL g hg) hne)),
      mark_eq_zero_of_mem hg ((F.natCard_fixRows R' g).trans (hR' g (hL g hg) hne))]
  · push Not at hex
    rw [mark_of_forall_eq_one hex, mark_of_forall_eq_one hex, hc]

/-- **Equal marks on chains for even `n`**, for two free row systems of the
same size. -/
theorem chainMark_eq_of_free (hR : FreeRows F R) (hR' : FreeRows F R')
    (hc : Nat.card R = Nat.card R') (n : ℕ) (hn2 : 2 ≤ n) (hn : n % 2 = 0)
    (H : Subgroup F.G) :
    mark H (R.chains n) = mark H (R'.chains n) := by
  by_cases hA : ∀ h ∈ H, h.2 = 1
  · -- `H` keeps the layers
    rw [mark_chains_of_trivial (S := F.toSpec) R n H (fun h hh => F.layerAct_of_eq_one (hA h hh)),
      mark_chains_of_trivial (S := F.toSpec) R' n H (fun h hh => F.layerAct_of_eq_one (hA h hh)),
      rowMark_eq_of_free hR hR' hc H hA]
  · -- some `h₀ ∈ H` reverses the layers
    push Not at hA
    obtain ⟨h₀, h₀H, hne⟩ := hA
    have hv : h₀.2 = Z2.v := (Z2.eq_one_or_eq_v h₀.2).resolve_left hne
    have hdich : ∀ h ∈ H,
        F.toSpec.layerAct n h.2 = 1 ∨ F.toSpec.layerAct n h.2 = Fin.revPerm :=
      fun h _ => (Z2.eq_one_or_eq_v h.2).imp F.layerAct_of_eq_one F.layerAct_of_eq_v
    have e1 := mark_chains_of_rev (S := F.toSpec) R (H := H) h₀H (F.layerAct_of_eq_v hv) hdich hn
    have e2 := mark_chains_of_rev (S := F.toSpec) R' (H := H) h₀H (F.layerAct_of_eq_v hv) hdich hn
    -- the part of `H` keeping the layers keeps the layer order (`n ≥ 2`)
    have hL : ∀ h ∈ (keepPart (S := F.toSpec) n H : Subgroup F.G), h.2 = 1 := by
      intro h hh
      have hk := (mem_layerKer (S := F.toSpec) n).1 hh.2
      rcases Z2.eq_one_or_eq_v h.2 with h1 | hv'
      · exact h1
      · exact absurd ((F.layerAct_of_eq_v hv').symm.trans hk) (revPerm_ne_one hn2)
    exact e1.trans ((congrArg (· ^ (n / 2)) (rowMark_eq_of_free hR hR' hc _ hL)).trans e2.symm)

/-- **Dichotomy for free row systems**: if both systems are free, have the
same size, and some `g` reversing the layers fixes rows of `R` (with `g²`)
but none of `R'`, then for `n ≥ 2` the chain sets are isomorphic `G`-sets
**iff `n` is even**. -/
theorem chainsEquiv_iff_even_of_free [Fintype F.P] (hR : FreeRows F R) (hR' : FreeRows F R')
    (hc : Nat.card R = Nat.card R') (g : F.G) (hg : g.2 ≠ 1) (h1 : F.fixRows R g ≠ 0)
    (h1' : F.fixRows R (g * g) ≠ 0) (h2 : F.fixRows R' g = 0) (n : ℕ) (hn : 2 ≤ n) :
    (∃ e : R.chains n ≃ R'.chains n, IsEquivariant (G := F.G) e) ↔ n % 2 = 0 := by
  constructor
  · intro he
    by_contra hodd
    exact not_chainsEquiv_of_rev g hg h1 h1' h2 n (by omega) he
  · intro heven
    exact (exists_equiv_iff_marks (G := F.G) _ _).2
      (chainMark_eq_of_free hR hR' hc n hn heven)

/-! ## Marks of any subgroup on chains, from a row triple -/

section Triple

variable (R)

/-- The number of valid rows fixed by every element of `U`. -/
def flipRowMark (U : Finset F.G) : ℕ :=
  (Finset.univ.filter fun w : F.toSpec.Row => w ∈ R ∧ ∀ h ∈ U, h • w = w).card

/-- The row data of a subgroup given by its elements `U`: whether it keeps
the layers, its mark on rows, and the mark of its layer-keeping part. -/
def flipRowTriple (U : Finset F.G) : Bool × ℕ × ℕ :=
  (decide (∀ h ∈ U, h.2 = 1), flipRowMark R U, flipRowMark R (U.filter (·.2 = 1)))

/-- The mark on `n`-layer chains from a row triple: `aⁿ` if the subgroup
keeps the layers, `b^(n/2) · a^(n%2)` otherwise. -/
def flipChainMark (t : Bool × ℕ × ℕ) (n : ℕ) : ℕ :=
  if t.1 then t.2.1 ^ n else t.2.2 ^ (n / 2) * t.2.1 ^ (n % 2)

lemma mark_eq_flipRowMark (H : Subgroup F.G) (U : Finset F.G) (hU : ∀ g, g ∈ H ↔ g ∈ U) :
    mark H R = flipRowMark R U := by
  rw [flipRowMark, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun w => ⟨w.1.1, w.1.2, fun h hh => congrArg Subtype.val (w.2 h ((hU h).2 hh))⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, fun h hh => Subtype.ext (w.2.2 h ((hU h).1 hh))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **The mark of any subgroup on the chains, for every `n`**, from the row
triple of its elements. -/
theorem mark_chains_eq_flipChainMark (H : Subgroup F.G) (U : Finset F.G)
    (hU : ∀ g, g ∈ H ↔ g ∈ U) (n : ℕ) :
    mark H (R.chains n) = flipChainMark (flipRowTriple R U) n := by
  by_cases hp : ∀ h ∈ U, h.2 = 1
  · rw [mark_chains_of_trivial (S := F.toSpec) R n H
      (fun h hh => F.layerAct_of_eq_one (hp h ((hU h).1 hh))), mark_eq_flipRowMark R H U hU]
    unfold flipChainMark flipRowTriple
    simp [decide_eq_true hp]
  · push Not at hp
    obtain ⟨h₀, h₀U, hv⟩ := hp
    have hv' : h₀.2 = Z2.v := (Z2.eq_one_or_eq_v h₀.2).resolve_left hv
    rw [mark_chains_of_rev_all (S := F.toSpec) R ((hU h₀).2 h₀U) (F.layerAct_of_eq_v hv')
      (fun h _ => (Z2.eq_one_or_eq_v h.2).imp F.layerAct_of_eq_one F.layerAct_of_eq_v),
      mark_eq_flipRowMark R H U hU]
    have hd : decide (∀ h ∈ U, h.2 = 1) = false := decide_eq_false fun h => hv (h h₀ h₀U)
    simp only [flipChainMark, flipRowTriple, hd, Bool.false_eq_true, ite_false]
    congr 1
    rcases lt_or_ge n 2 with hn | hn
    · rw [show n / 2 = 0 by omega, pow_zero, pow_zero]
    · congr 1
      refine mark_eq_flipRowMark R _ _ fun g => ?_
      rw [Subgroup.mem_inf, mem_layerKer, Finset.mem_filter, hU]
      refine and_congr_right fun _ => ⟨fun hk => ?_, F.layerAct_of_eq_one⟩
      rcases Z2.eq_one_or_eq_v g.2 with h1 | hv''
      · exact h1
      · exact absurd ((F.layerAct_of_eq_v hv'').symm.trans hk) (revPerm_ne_one hn)

end Triple

end ColumnarGSets.Alphabets
