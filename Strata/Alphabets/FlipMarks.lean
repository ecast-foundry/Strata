module

public import Strata.Framework.Flip
public import Strata.Alphabets.Equivalence
public import Strata.Alphabets.SubgroupMarks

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
  coincide for even `n` (layers pair up), and the Marks Lemma gives an
  isomorphism. This is the mechanism of the BPL/BU dichotomy
  (`Instances/JAM/Dichotomy.lean`), here for any flip spec.

## Main results

- `not_chainsEquiv_of_keep`, `not_chainsEquiv_of_rev`.
- `rowMark_eq_of_free`, `chainMark_eq_of_free`.
- **`chainsEquiv_iff_even_of_free`**: the dichotomy "isomorphic iff `n` is
  even", from finite row data.
- `mark_chains_flip`: the mark of any subgroup on the `n`-layer chains,
  for every `n`, from a row triple (`mark_chains_eq_chainMarkOf` for flip
  specs).

## References

-/

@[expose] public section

namespace Strata.Alphabets

open Strata.Framework
open Strata.Framework.ColumnarSpec

variable {F : FlipSpec} [Fintype F.A] [DecidableEq F.A]
  {R R' : RowSystem F.toSpec} [DecidablePred (· ∈ R)] [DecidablePred (· ∈ R')]

/-! ## Obstructions -/

/-- **Not isomorphic for `n ≥ 1`**: `g` keeps the layers, fixes some row of
`R` and no row of `R'`. -/
theorem not_chainsEquiv_of_keep (g : F.G) (hg : g.2 = 1) (h1 : fixRows R g ≠ 0)
    (h2 : fixRows R' g = 0) (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ e : R.chains n ≃ R'.chains n, IsEquivariant (G := F.G) e := by
  rintro ⟨e, he⟩
  have h := natCard_fixed_eq he g
  rw [natCard_fixed_chains (S := F.toSpec.toSpec) F.eps R F.isFlip n g,
    natCard_fixed_chains (S := F.toSpec.toSpec) F.eps R' F.isFlip n g] at h
  have hε : F.eps g = 1 := hg
  rw [fixCount, fixCount, ite_eq_left hε, ite_eq_left hε, h2, zero_pow (by omega : n ≠ 0)] at h
  exact pow_ne_zero n h1 h

/-- **Not isomorphic for odd `n`**: `g` reverses the layers, `g` and `g²`
fix some row of `R`, and `g` fixes no row of `R'`. -/
theorem not_chainsEquiv_of_rev (g : F.G) (hg : g.2 ≠ 1) (h1 : fixRows R g ≠ 0)
    (h1' : fixRows R (g * g) ≠ 0) (h2 : fixRows R' g = 0) (n : ℕ) (hn : n % 2 = 1) :
    ¬ ∃ e : R.chains n ≃ R'.chains n, IsEquivariant (G := F.G) e := by
  rintro ⟨e, he⟩
  have h := natCard_fixed_eq he g
  rw [natCard_fixed_chains (S := F.toSpec.toSpec) F.eps R F.isFlip n g,
    natCard_fixed_chains (S := F.toSpec.toSpec) F.eps R' F.isFlip n g] at h
  have hε : F.eps g ≠ 1 := hg
  rw [fixCount, fixCount, ite_eq_right hε, ite_eq_right hε, hn, pow_one, pow_one, h2, mul_zero] at h
  exact mul_ne_zero (pow_ne_zero _ h1') h1 h

/-! ## Equal marks for even `n` -/

/-- `R` is *free*: no element other than `1` that keeps the layers fixes a
valid row. -/
def FreeRows (F : FlipSpec) [Fintype F.A] [DecidableEq F.A] (R : RowSystem F.toSpec)
    [DecidablePred (· ∈ R)] : Prop :=
  ∀ g : F.G, g.2 = 1 → g ≠ 1 → fixRows R g = 0

/-- Two free row systems of the same size have the same marks on every
subgroup that keeps the layers. -/
theorem rowMark_eq_of_free (hR : FreeRows F R) (hR' : FreeRows F R')
    (hc : Nat.card R = Nat.card R') (L : Subgroup F.G) (hL : ∀ h ∈ L, h.2 = 1) :
    mark L R = mark L R' := by
  by_cases hex : ∃ g ∈ L, g ≠ 1
  · obtain ⟨g, hg, hne⟩ := hex
    rw [mark_eq_zero_of_mem hg ((natCard_fixRows R g).trans (hR g (hL g hg) hne)),
      mark_eq_zero_of_mem hg ((natCard_fixRows R' g).trans (hR' g (hL g hg) hne))]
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
    (hc : Nat.card R = Nat.card R') (g : F.G) (hg : g.2 ≠ 1) (h1 : fixRows R g ≠ 0)
    (h1' : fixRows R (g * g) ≠ 0) (h2 : fixRows R' g = 0) (n : ℕ) (hn : 2 ≤ n) :
    (∃ e : R.chains n ≃ R'.chains n, IsEquivariant (G := F.G) e) ↔ n % 2 = 0 := by
  constructor
  · intro he
    by_contra hodd
    exact not_chainsEquiv_of_rev g hg h1 h1' h2 n (by omega) he
  · intro heven
    exact (exists_equiv_iff_marks (G := F.G) _ _).2
      (chainMark_eq_of_free hR hR' hc n hn heven)

/-! ## Marks of any subgroup on chains -/

/-- In a flip spec, every `t ≠ 1` of `K = ℤ/2` reverses the layers. -/
lemma flip_layerAct_rev (F : FlipSpec) :
    ∀ (n : ℕ) (t : F.toSpec.K), t ≠ 1 → F.toSpec.layerAct n t = Fin.revPerm :=
  fun _ t ht => F.layerAct_of_eq_v ((Z2.eq_one_or_eq_v t).resolve_left ht)

/-- **The mark of any subgroup on the chains of a flip spec, for every
`n`**, from the row triple of its elements: `mark_chains_eq_chainMarkOf`
(`Alphabets/SubgroupMarks.lean`) for flip specs. -/
theorem mark_chains_flip (R : RowSystem F.toSpec) [DecidablePred (· ∈ R)] (H : Subgroup F.G)
    (U : Finset F.G) (hU : ∀ g, g ∈ H ↔ g ∈ U) (n : ℕ) :
    mark H (R.chains n) = chainMarkOf (rowTripleOf R U) n :=
  mark_chains_eq_chainMarkOf R (flip_layerAct_rev F) H U hU n

end Strata.Alphabets
