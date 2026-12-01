module

public import ColumnarGSets.Instances.Square.Subgroups
public import ColumnarGSets.Alphabets.Equivalence
public meta import ColumnarGSets.Instances.Square.Subgroups

/-!
# Adjacent-planar and diagonal-buckled: same counts, different `G`-sets

The adjacent-planar option (`[+j, +j, 0, 0]`) and the diagonal-buckled
option (`[+j, 0, −j, 0]`) of the square cell have the same profile, hence
the same number of orbits for every number of layers
(`profile_adjP_eq_diagB`, `orbits_adjP`, `orbits_diagB`). They are
nevertheless **never isomorphic `G`-sets** for `n ≥ 1` layers.

The witness is the diagonal reflection `d = (s r⁰, 1)` of `D₄ × ℤ/2`. It
keeps the layer order, fixes the corners `0` and `2` and swaps `1` and `3`:

- it fixes no adjacent row (an adjacent pair is never `d`-invariant);
- it fixes 2 diagonal-buckled rows (the two rows with the atoms on the
  diagonal `{0, 2}`, which `d` keeps in place, signs included).

Since `d` keeps the layers, it fixes `0ⁿ = 0` adjacent-planar chains and
`2ⁿ` diagonal-buckled chains. The profiles coincide only as multisets: on
the adjacent side the 2-row fixers are the reflections through edge
midpoints, which are not conjugate to `d`.

Compare with BPL/BU (`Instances/JAM/Dichotomy.lean`, Prop. 5.10), which are
isomorphic for even `n`: here equal counts never give an isomorphism.

## Main results

- `fixRows_adjP_d`, `fixRows_diagB_d`: `d` fixes 0 and 2 rows.
- `not_rowsEquiv_adjP_diagB`: not row-level equivalent.
- **`not_chainsEquiv_adjP_diagB`**: for every `n ≥ 1`, no `G`-equivariant
  bijection between the chains, although the orbit counts are equal.

## References

- Paper §3 `subsec:further-instances`, Prop. 5.10 (`prop:bplbu`) for the
  JAM analogue, Lemma 4.5.
-/

@[expose] public section

namespace ColumnarGSets.Instances.Square

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets

/-! ## The common group -/

instance (n : ℕ) : MulAction GS (adjP.chains n) :=
  inferInstanceAs (MulAction (sqPlanar Unit).G _)
instance (n : ℕ) : MulAction GS (diagB.chains n) :=
  inferInstanceAs (MulAction (sqBuckled Unit).G _)
instance : MulAction GS adjP := inferInstanceAs (MulAction (sqPlanar Unit).G _)
instance : MulAction GS diagB := inferInstanceAs (MulAction (sqBuckled Unit).G _)

/-- The diagonal reflection `d = (s r⁰, 1)`, in the common group and in the
groups of each spec. -/
abbrev dS : GS := (DihedralGroup.sr 0, 1)
abbrev dP : (sqPlanar Unit).G := (DihedralGroup.sr 0, 1)
abbrev dB : (sqBuckled Unit).G := (DihedralGroup.sr 0, 1)

/-! ## Fixed rows and chains -/

/-- `d` fixes no adjacent-planar row. -/
theorem fixRows_adjP_d : (sqPlanar Unit).fixRows adjP dP = 0 := by native_decide

/-- `d` fixes two diagonal-buckled rows. -/
theorem fixRows_diagB_d : (sqBuckled Unit).fixRows diagB dB = 2 := by native_decide

/-- Fixed chains of a flip spec, as a cardinal on the subtype of chains. -/
lemma natCard_fixed_chains_flip (F : FlipSpec) [Fintype F.A] [DecidableEq F.A]
    (R : RowSystem F.toSpec) [DecidablePred (· ∈ R)] (n : ℕ) (g : F.G) :
    Nat.card {x : R.chains n // g • x = x} = F.fixCount R n g :=
  (RowSystem.natCard_fixed_subtype R g).trans (F.card_fixed_flip R n g)

/-! ## Not isomorphic -/

/-- **Not row-level equivalent**: `d` fixes no adjacent-planar row and two
diagonal-buckled rows. -/
theorem not_rowsEquiv_adjP_diagB : ¬ ∃ e : adjP ≃ diagB, IsEquivariant (G := GS) e := by
  rintro ⟨e, he⟩
  have h := natCard_fixed_eq he dS
  have h1 : Nat.card {w : adjP // dS • w = w} = 0 :=
    ((sqPlanar Unit).natCard_fixRows adjP dP).trans fixRows_adjP_d
  have h2 : Nat.card {w : diagB // dS • w = w} = 2 :=
    ((sqBuckled Unit).natCard_fixRows diagB dB).trans fixRows_diagB_d
  omega

/-- **Adjacent-planar and diagonal-buckled are never isomorphic**: for every
`n ≥ 1`, there is no `G`-equivariant bijection between their `n`-layer
chains, although their orbit counts coincide (`orbits_adjP`,
`orbits_diagB`). `d` keeps the layers, so it fixes `0ⁿ = 0` chains on one
side and `2ⁿ` on the other. -/
theorem not_chainsEquiv_adjP_diagB (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ e : adjP.chains n ≃ diagB.chains n, IsEquivariant (G := GS) e := by
  rintro ⟨e, he⟩
  have h := natCard_fixed_eq he dS
  have hP : (sqPlanar Unit).fixCount adjP n dP = 0 := by
    simp [FlipSpec.fixCount, fixRows_adjP_d, zero_pow (Nat.one_le_iff_ne_zero.1 hn)]
  have hB : (sqBuckled Unit).fixCount diagB n dB = 2 ^ n := by
    simp [FlipSpec.fixCount, fixRows_diagB_d]
  have h1 : Nat.card {x : adjP.chains n // dS • x = x} = 0 :=
    (natCard_fixed_chains_flip _ adjP n dP).trans hP
  have h2 : Nat.card {x : diagB.chains n // dS • x = x} = 2 ^ n :=
    (natCard_fixed_chains_flip _ diagB n dB).trans hB
  have : 0 < 2 ^ n := by positivity
  omega

end ColumnarGSets.Instances.Square
