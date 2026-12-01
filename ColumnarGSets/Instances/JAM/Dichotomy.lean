module

public import ColumnarGSets.Instances.JAM.Enumeration
public import ColumnarGSets.Alphabets.Equivalence
public import ColumnarGSets.Alphabets.SubgroupMarks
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
- **isomorphic for even `n`**: the marks of all subgroups coincide
  (`chainMark_BPL_BU`, via `Alphabets/SubgroupMarks.lean`), and marks
  determine the `G`-set (Lemma 4.5, `Alphabets/Marks.lean`).

Together: **Proposition 5.10** (`prop_5_10`): for `n ≥ 2`,
`X_n^BPL ≅ X_n^BU` as `G`-sets iff `n` is even.

So the orbit count does not determine the `G`-set, and row-level
equivalence is strictly stronger than equal counts (Theorem D).

## Main results

- `card_orbits_BPL_eq_BU`: equal orbit counts for all `n ≥ 2`.
- `not_rowsEquiv_BPL_BU`: no `G`-equivariant bijection between the rows.
- **`not_chainsEquiv_BPL_BU_odd`**: no `G`-equivariant bijection between
  the chains for odd `n`.
- `fixed_BPL_eq_BU_even`: equal fixed-point counts of every `g` for even `n`.
- `rowMark_BPL_BU`, `chainMark_BPL_BU`: equal marks of every subgroup.
- **`prop_5_10`**: the full dichotomy.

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

/-! The row counts below are computed on the group (`orbitFix`), checked by
the kernel: no `native_decide`. -/

/-- The base rows of BPL and BU. -/
abbrev baseBPL : (jamSpec (Fin 2) .planar).Row := mkRow .zero (.pos 0) (.pos 1)
abbrev baseBU : (jamSpec (Fin 2) .buckled).Row := mkRow .zero (.pos 0) (.neg 0)

lemma fixRows_BPL_eq (g : Gs (Fin 2) .planar) : fixRows bplRows g = orbitFix baseBPL g :=
  fixRows_eq_orbitFix bplRows baseBPL (mem_generated_single _) g
lemma fixRows_BU_eq (g : Gs (Fin 2) .buckled) : fixRows buRows g = orbitFix baseBU g :=
  fixRows_eq_orbitFix buRows baseBU (mem_generated_single _) g

theorem fixRows_BPL_v : fixRows bplRows vP = 6 := (fixRows_BPL_eq _).trans (by decide +kernel)
theorem fixRows_BPL_vv : fixRows bplRows (vP * vP) = 6 :=
  (fixRows_BPL_eq _).trans (by decide +kernel)
theorem fixRows_BU_v : fixRows buRows vB = 0 := (fixRows_BU_eq _).trans (by decide +kernel)

/-- The group of BPL as the group of BU (they are the same `S₃ × ℤ/2`). -/
def toB (g : Gs (Fin 2) .planar) : Gs (Fin 2) .buckled := g

/-- Rows: the fixed-row counts of every `g` (when it keeps the layer
order) and of every `g²` coincide for BPL and BU. -/
theorem fixRows_BPL_BU : ∀ g : Gs (Fin 2) .planar,
    (g.2 = 1 → fixRows bplRows g = fixRows buRows (toB g)) ∧
      fixRows bplRows (g * g) = fixRows buRows (toB (g * g)) := by
  have h : ∀ g : Gs (Fin 2) .planar,
      (g.2 = 1 → orbitFix baseBPL g = orbitFix baseBU (toB g)) ∧
        orbitFix baseBPL (g * g) = orbitFix baseBU (toB (g * g)) := by decide +kernel
  simpa only [fixRows_BPL_eq, fixRows_BU_eq] using h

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

/-! ## The "if" direction: marks of all subgroups, and Lemma 4.5 -/

instance {Atom : Type} {o : OptionType} : DecidableEq (jamSpec Atom o).P :=
  inferInstanceAs (DecidableEq (Equiv.Perm (Fin 3)))

/-- In BPL and BU, an element that keeps the layer order and is not the
identity fixes no row: the three tokens of every row are distinct. -/
theorem fixRows_nontrivial : ∀ g : Gs (Fin 2) .planar, g.2 = 1 → g ≠ 1 →
    fixRows bplRows g = 0 ∧ fixRows buRows (toB g) = 0 := by
  have h : ∀ g : Gs (Fin 2) .planar, g.2 = 1 → g ≠ 1 →
      orbitFix baseBPL g = 0 ∧ orbitFix baseBU (toB g) = 0 := by decide +kernel
  simpa only [fixRows_BPL_eq, fixRows_BU_eq] using h

/-- The number of valid rows is the number fixed by `1`. -/
lemma natCard_eq_fixRows_one {Atom : Type} {o : OptionType} [Fintype Atom] [DecidableEq Atom]
    (R : RowSystem (jamSpec Atom o)) [DecidablePred (· ∈ R)] : Nat.card R = fixRows R 1 := by
  rw [← natCard_fixRows]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun w => one_smul _ w)).symm

theorem natCard_bplRows : Nat.card bplRows = 6 :=
  (natCard_eq_fixRows_one _).trans ((fixRows_BPL_eq _).trans (by decide +kernel))

theorem natCard_buRows : Nat.card buRows = 6 :=
  (natCard_eq_fixRows_one _).trans ((fixRows_BU_eq _).trans (by decide +kernel))

/-- Marks on rows: every subgroup that keeps the layer order has the same
mark on BPL rows as on BU rows (`6` if trivial, `0` otherwise). -/
theorem rowMark_BPL_BU (L : Subgroup GJ) (hL : ∀ h ∈ L, h.2 = 1) :
    mark L bplRows = mark L buRows := by
  by_cases hex : ∃ g ∈ L, g ≠ 1
  · obtain ⟨g, hg, hne⟩ := hex
    obtain ⟨h1, h2⟩ := fixRows_nontrivial g (hL g hg) hne
    rw [mark_eq_zero_of_mem hg ((natCard_fixRows bplRows g).trans h1),
      mark_eq_zero_of_mem hg ((natCard_fixRows buRows (toB g)).trans h2)]
  · push Not at hex
    rw [mark_of_forall_eq_one hex, mark_of_forall_eq_one hex, natCard_bplRows, natCard_buRows]

lemma layerAct_of_eq_one {Atom : Type} {o : OptionType} {n : ℕ} {t : (jamSpec Atom o).K}
    (h : t = 1) : (jamSpec Atom o).layerAct n t = 1 := by
  rw [h]; exact map_one _

lemma layerAct_of_eq_v {Atom : Type} {o : OptionType} {n : ℕ} {t : (jamSpec Atom o).K}
    (h : t = Z2.v) : (jamSpec Atom o).layerAct n t = Fin.revPerm := by
  rw [jamSpec_layerAct, h]; exact layerFlip_v

/-- **Marks of every subgroup coincide for even `n`.** -/
theorem chainMark_BPL_BU (n : ℕ) (hn2 : 2 ≤ n) (hn : n % 2 = 0) (H : Subgroup GJ) :
    mark H (bplRows.chains n) = mark H (buRows.chains n) := by
  by_cases hA : ∀ h ∈ H, h.2 = 1
  · -- (A): `H` keeps the layers
    have e1 : mark H (bplRows.chains n) = mark H bplRows ^ n :=
      mark_chains_of_trivial (S := jamSpec (Fin 2) .planar) bplRows n H
        (fun h hh => layerAct_of_eq_one (hA h hh))
    have e2 : mark H (buRows.chains n) = mark H buRows ^ n :=
      mark_chains_of_trivial (S := jamSpec (Fin 2) .buckled) buRows n H
        (fun h hh => layerAct_of_eq_one (hA h hh))
    rw [e1, e2, rowMark_BPL_BU H hA]
  · -- (B): some `h₀ ∈ H` reverses the layers
    push Not at hA
    obtain ⟨h₀, h₀H, hne⟩ := hA
    have hv : h₀.2 = Z2.v := (Z2.eq_one_or_eq_v h₀.2).resolve_left hne
    have hdich : ∀ (o : OptionType), ∀ h ∈ H,
        (jamSpec (Fin 2) o).layerAct n h.2 = 1 ∨ (jamSpec (Fin 2) o).layerAct n h.2 = Fin.revPerm :=
      fun o h _ => (Z2.eq_one_or_eq_v h.2).imp layerAct_of_eq_one layerAct_of_eq_v
    have e1 := mark_chains_of_rev (S := jamSpec (Fin 2) .planar) bplRows (H := H) h₀H
      (layerAct_of_eq_v hv) (hdich .planar) hn
    have e2 := mark_chains_of_rev (S := jamSpec (Fin 2) .buckled) buRows (H := H) h₀H
      (layerAct_of_eq_v hv) (hdich .buckled) hn
    -- the part of `H` keeping the layers keeps the layer order (`n ≥ 2`)
    have hL : ∀ h ∈ (keepPart (S := jamSpec (Fin 2) .planar) n H : Subgroup GJ), h.2 = 1 := by
      intro h hh
      have hk := (mem_layerKer (S := jamSpec (Fin 2) .planar) n).1 hh.2
      rcases Z2.eq_one_or_eq_v h.2 with h1 | hv'
      · exact h1
      · exact absurd ((layerAct_of_eq_v hv').symm.trans hk) (revPerm_ne_one hn2)
    have := rowMark_BPL_BU _ hL
    exact e1.trans ((congrArg (· ^ (n / 2)) this).trans e2.symm)

/-- **Proposition 5.10 (BPL/BU dichotomy)**: for `n ≥ 2` layers, the BPL
and BU chain sets are isomorphic `G`-sets **if and only if** `n` is even.
"Only if": `v` fixes BPL chains and no BU chain for odd `n`. "If": the
marks of all subgroups coincide for even `n`, and marks determine the
`G`-set (Lemma 4.5). -/
theorem prop_5_10 (n : ℕ) (hn : 2 ≤ n) :
    (∃ e : bplRows.chains n ≃ buRows.chains n, IsEquivariant (G := GJ) e) ↔ n % 2 = 0 := by
  constructor
  · intro he
    by_contra h
    exact not_chainsEquiv_BPL_BU_odd n (by omega) he
  · intro h
    exact (exists_equiv_iff_marks (G := GJ) _ _).2 (chainMark_BPL_BU n hn h)

end ColumnarGSets.Instances.JAM
