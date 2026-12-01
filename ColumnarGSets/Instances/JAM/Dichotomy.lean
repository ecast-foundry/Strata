module

public import ColumnarGSets.Instances.JAM.Enumeration
public import ColumnarGSets.Alphabets.Equivalence
public meta import ColumnarGSets.Instances.JAM.Enumeration
public meta import ColumnarGSets.Instances.JAM.Spec

/-!
# The BPL/BU dichotomy: same counts, different `G`-sets

BPL (planar, `[+0, +j, +k]`) and BU (buckled, `[+0, +j, −j]`) have the
same number of orbits for every number of layers `n ≥ 2` (same closed
form). Yet they are different `G`-sets:

- **not row-level equivalent**: `v` fixes all 6 BPL rows (it only flips the
  layer order) and no BU row (it also flips the signs);
- **not chain-level equivalent for odd `n`**: `v` fixes `6^((n+1)/2)` BPL
  chains (palindromes) and no BU chain (the middle layer would have to be
  sign-invariant). This is the "only if" direction of the paper's
  Proposition 5.10 (`prop:bplbu`).
- **for even `n`**, every element of `G` fixes as many BPL chains as BU
  chains (equal permutation characters). The paper's "if" direction,
  `X_n^BPL ≅ X_n^BU` for even `n`, needs the marks of all 16 subgroups and
  Lemma 4.5; it is pending.

So the orbit count does not determine the `G`-set, and row-level
equivalence is strictly stronger than equal counts (Theorem D).

## Main results

- `card_orbits_BPL_eq_BU`: equal orbit counts for all `n ≥ 2`.
- `not_rowsEquiv_BPL_BU`: no `G`-equivariant bijection between the rows.
- **`not_chainsEquiv_BPL_BU_odd`**: no `G`-equivariant bijection between
  the chains for odd `n`.
- `fixed_BPL_eq_BU_even`: equal fixed-point counts of every `g` for even `n`.

## References

- Paper §4, Prop. 5.10 (`prop:bplbu`), `tab:marks-k2`, `lem:marks-class`.
- Local notes `teoria-alfabetos.md` (Theorem D).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets

/-- The common group `G = S₃ × ℤ/2` of BPL and BU. -/
abbrev GJ : Type := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)

instance (n : ℕ) : MulAction GJ (bplRows.chains n) :=
  inferInstanceAs (MulAction (Gs (Fin 2) .planar) _)
instance (n : ℕ) : MulAction GJ (buRows.chains n) :=
  inferInstanceAs (MulAction (Gs (Fin 2) .buckled) _)
instance : MulAction GJ bplRows := inferInstanceAs (MulAction (Gs (Fin 2) .planar) _)
instance : MulAction GJ buRows := inferInstanceAs (MulAction (Gs (Fin 2) .buckled) _)

/-- The generator `v` of the layer group, in the common group and in the
groups of each spec. -/
abbrev vJ : GJ := (1, Z2.v)
abbrev vP : Gs (Fin 2) .planar := (1, Z2.v)
abbrev vB : Gs (Fin 2) .buckled := (1, Z2.v)

/-! ## Fixed points -/

/-- Fixed points of `g` on the valid chains, from the cycle count. -/
lemma natCard_fixed_chains {Atom : Type} {o : OptionType} [Fintype Atom] [DecidableEq Atom]
    (R : RowSystem (jamSpec Atom o)) [DecidablePred (· ∈ R)] (n : ℕ) (g : Gs Atom o) :
    Nat.card {x : R.chains n // g • x = x} = fixCount R n g :=
  (RowSystem.natCard_fixed_subtype R g).trans (card_fixed_jam R n g)

theorem fixRows_BPL_v : fixRows bplRows vP = 6 := by native_decide
theorem fixRows_BPL_vv : fixRows bplRows (vP * vP) = 6 := by native_decide
theorem fixRows_BU_v : fixRows buRows vB = 0 := by native_decide

/-- The group of BPL as the group of BU (they are the same `S₃ × ℤ/2`). -/
def toB (g : Gs (Fin 2) .planar) : Gs (Fin 2) .buckled := g

/-- Rows: the fixed-row counts of every `g` (when it keeps the layer
order) and of every `g²` coincide for BPL and BU. -/
theorem fixRows_BPL_BU : ∀ g : Gs (Fin 2) .planar,
    (g.2 = 1 → fixRows bplRows g = fixRows buRows (toB g)) ∧
      fixRows bplRows (g * g) = fixRows buRows (toB (g * g)) := by
  native_decide

lemma vP_ne : ¬ vP.2 = 1 := by decide
lemma vB_ne : ¬ vB.2 = 1 := by decide

/-! ## Equal counts -/

/-- **BPL and BU have the same number of orbits** for every `n ≥ 2`. -/
theorem card_orbits_BPL_eq_BU (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .planar) (bplRows.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (buRows.chains n))) := by
  have h1 := card_orbits_BPL n hn
  have h2 := card_orbits_BU n hn
  rw [Burnside.closedFormNumBU, ← h1] at h2
  omega

/-! ## Different `G`-sets -/

/-- **BPL and BU are not row-level equivalent**: `v` fixes the 6 BPL rows
and no BU row. -/
theorem not_rowsEquiv_BPL_BU : ¬ ∃ e : bplRows ≃ buRows, IsEquivariant (G := GJ) e := by
  rintro ⟨e, he⟩
  have h := natCard_fixed_eq he vJ
  have h1 : Nat.card {w : bplRows // vJ • w = w} = 6 :=
    (natCard_fixRows bplRows vP).trans fixRows_BPL_v
  have h2 : Nat.card {w : buRows // vJ • w = w} = 0 :=
    (natCard_fixRows buRows vB).trans fixRows_BU_v
  omega

/-- **Proposition 5.10, "only if"**: for an odd number of layers, the BPL
and BU chain sets are not isomorphic `G`-sets, although they have the same
number of orbits: `v` fixes `6^(n/2) · 6` BPL chains and no BU chain. -/
theorem not_chainsEquiv_BPL_BU_odd (n : ℕ) (hn : n % 2 = 1) :
    ¬ ∃ e : bplRows.chains n ≃ buRows.chains n, IsEquivariant (G := GJ) e := by
  rintro ⟨e, he⟩
  have h := natCard_fixed_eq he vJ
  have hP : fixCount bplRows n vP = 6 ^ (n / 2) * 6 := by
    unfold fixCount
    split_ifs with hv
    · exact absurd hv vP_ne
    · rw [fixRows_BPL_vv, fixRows_BPL_v, hn, pow_one]
  have hB : fixCount buRows n vB = 0 := by
    unfold fixCount
    split_ifs with hv
    · exact absurd hv vB_ne
    · rw [fixRows_BU_v, hn, pow_one, mul_zero]
  have h1 : Nat.card {x : bplRows.chains n // vJ • x = x} = 6 ^ (n / 2) * 6 :=
    (natCard_fixed_chains bplRows n vP).trans hP
  have h2 : Nat.card {x : buRows.chains n // vJ • x = x} = 0 :=
    (natCard_fixed_chains buRows n vB).trans hB
  have : 0 < 6 ^ (n / 2) * 6 := by positivity
  omega

/-- For an even number of layers, every `g ∈ G` fixes as many BPL chains
as BU chains (equal permutation characters), consistent with the paper's
`X_n^BPL ≅ X_n^BU` for even `n`. -/
theorem fixed_BPL_eq_BU_even (n : ℕ) (hn : n % 2 = 0) (g : Gs (Fin 2) .planar) :
    Nat.card {x : bplRows.chains n // g • x = x} =
      Nat.card {x : buRows.chains n // toB g • x = x} := by
  rw [natCard_fixed_chains, natCard_fixed_chains]
  obtain ⟨h1, h2⟩ := fixRows_BPL_BU g
  unfold fixCount
  split_ifs with ha hb hb
  · exact congrArg (· ^ n) (h1 ha)
  · exact absurd ha hb
  · exact absurd hb ha
  · rw [hn, pow_zero, pow_zero]
    exact congrArg (· ^ (n / 2) * 1) h2

end ColumnarGSets.Instances.JAM
