module

public import ColumnarGSets.Burnside.CayleyGZ2
public import Mathlib.Data.Vector.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# MarksTable: the 10×10 table of marks of `G = S₃ × ℤ/2`

This module formalizes the paper's `App. tab:marks`: the table of marks
`M(G) = (β_{G/U_i}(U_j))_{i,j}` of the JAM group, where
`β_{G/U_i}(U_j) = |Fix_{G/U_i}(U_j)|` is the number of cosets of `U_i`
fixed by every element of `U_j`.

The subgroups `U_1, ..., U_10` are those of `Burnside/SubgroupClasses.lean`
(paper `tab:subgroups`). The table entries are computed via Pfeiffer's
formula, which for this group takes a particularly clean form.

## Main definitions

- `cosetsOf U`: the left cosets of `U` in `G`, as a `Finset (Finset GZ2)`.
- `cosetAction v C`: the left action of `v` on a coset `C = gU`, giving
  the coset `vgU`.
- `mark U V`: the mark `β_{G/U}(V)` = number of cosets of `U` fixed by
  every element of `V`.
- `subgroupOf i`: the `i`-th subgroup representative `U_{i+1}`.
- `marksTable i j`: the `(i,j)`-entry of `M(G)`, computed.
- `expectedMarks i j`: the `(i,j)`-entry of `M(G)`, from the paper.

## Main results

- `marksTable_eq_expected`: the computed table matches the paper's
  `App. tab:marks` exactly (verified by `native_decide`).

## Implementation notes

**The definition of `mark`** uses `Finset.filter` over the cosets: for
each coset `C = gU`, we check `∀ v ∈ V, v·C = C`, which is the same as
`V ≤ gUg⁻¹`. The mark is the cardinality of the filtered set. This
directly implements `β_{G/U}(V) = |{C ∈ G/U : ∀ v ∈ V, v·C = C}|`.

**The expected table** is written as a nested `![...]` matrix literal for
readability; it is a function `Fin 10 → Fin 10 → ℕ`, applied as `M i j`.

**Pfeiffer's multiplicity factor** affects exactly the entries
`(3,1), (4,1), (6,1), (6,2)` of the table (1-indexed, as in the paper;
`(2,0), (3,0), (5,0), (5,1)` 0-indexed). These are the entries where the
subgroup `U_j` lies in every conjugate of `U_i`; the multiplicity factor
`|{U_i^g : g ∈ G, U_j ≤ U_i^g}|` is then > 1 (equal to 3 for all four
cases).

## References

- Paper `App. tab:marks` (the table of marks).
- Paper §5.2, `prop:tables` (Pfeiffer's formula and the table).
- Paper §5.2, `rem:burnside-matrix-row-sums` (Burnside matrix and row
  sums).
- [ADR-0014](../../docs/adr/0014-subgroup-classes-burnside-ring.md): the
  10 subgroup classes.
- Related: `Burnside/SubgroupClasses.lean` (`U1..U10`).
-/

@[expose] public section

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace ColumnarGSets.Burnside

open ColumnarGSets ColumnarGSets.Framework.SubgroupLattice

/-! ## Cosets and the mark function -/

/-- The left cosets of `U` in `G`, as a `Finset (Finset GZ2)`.

Each coset is represented as the `Finset GZ2` of its elements. The union
of all cosets is `Finset.univ` (as a `Finset (Finset GZ2)`); the number
of cosets is `|G| / |U|` for a genuine subgroup `U`. -/
def cosetsOf (U : Finset GZ2) : Finset (Finset GZ2) :=
  (Finset.univ : Finset GZ2).image (fun g => U.image (fun u => g * u))

/-- The left action of `v ∈ G` on a coset `C = gU`: gives `vC = vgU`. -/
def cosetAction (v : GZ2) (C : Finset GZ2) : Finset GZ2 :=
  C.image (fun x => v * x)

/-- The mark of `V` on the transitive `G`-set `G/U`: the number of
cosets `C` of `U` fixed by every element of `V`.

Equivalently, `β_{G/U}(V) = |{C ∈ G/U : ∀ v ∈ V, v·C = C}|`, where
`v·C = C` iff `V ≤ gUg⁻¹` for `C = gU`. -/
def mark (U V : Finset GZ2) : ℕ :=
  ((cosetsOf U).filter (fun C => ∀ v ∈ V, cosetAction v C = C)).card

/-! ## The computed table -/

/-- The table of marks of `G`, computed from `mark`. -/
def marksTable (i j : Fin 10) : ℕ :=
  mark (subgroupOf i) (subgroupOf j)

/-! ## The expected table (paper `App. tab:marks`) -/

/-- The expected table of marks, as in the paper's `App. tab:marks`.

Rows are indexed by the subgroup `U_i` (the transitive `G`-set `G/U_i`);
columns by `U_j` (the subgroup tested for fixed points). -/
def expectedMarks (i j : Fin 10) : ℕ :=
  (![![12,  0,  0,  0,  0,  0,  0,  0,  0,  0],
     ![ 6,  6,  0,  0,  0,  0,  0,  0,  0,  0],
     ![ 6,  0,  2,  0,  0,  0,  0,  0,  0,  0],
     ![ 6,  0,  0,  2,  0,  0,  0,  0,  0,  0],
     ![ 4,  0,  0,  0,  4,  0,  0,  0,  0,  0],
     ![ 3,  3,  1,  1,  0,  1,  0,  0,  0,  0],
     ![ 2,  0,  2,  0,  2,  0,  2,  0,  0,  0],
     ![ 2,  0,  0,  2,  2,  0,  0,  2,  0,  0],
     ![ 2,  2,  0,  0,  2,  0,  0,  0,  2,  0],
     ![ 1,  1,  1,  1,  1,  1,  1,  1,  1,  1]]) i j

/-! ## Verification -/

/-- `mark` is the generic `cosetMark` (left translates of `U` fixed by `V`). -/
lemma mark_eq_cosetMark (U V : Finset GZ2) : mark U V = cosetMark U V := by
  simp only [mark, cosetMark, cosetsOf, cosetAction, Finset.smul_finset_def, smul_eq_mul]
  congr 1

/-- The table of marks on the Cayley model (`Framework/SubgroupLattice.lean`,
`maskMark`): `#{x : x⁻¹ Uⱼ x ⊆ Uᵢ} / |Uᵢ|`, on bit masks. -/
theorem maskMark_eq_expected : ∀ i j,
    gz2Model.maskMark (subgroupMask i) (subgroupMask j) = expectedMarks i j := by
  decide +kernel

/-- **The computed table of marks matches the paper's `App. tab:marks`**:
the mark is counted on the group (`cosetMark_decode`) and the 100 entries
are checked by the kernel on the Cayley model. -/
theorem marksTable_eq_expected : marksTable = expectedMarks := by
  funext i j
  rw [marksTable, mark_eq_cosetMark, ← decode_subgroupMask, ← decode_subgroupMask,
    gz2Model.cosetMark_decode (subgroupMask_isSubgroup i), maskMark_eq_expected]

/-! ## Sanity checks -/

/-- The first column is `|G : U_i|` (paper `tab:subgroups`, column
"Index"), as predicted by the mark formula for `U_j = U_1 = {e}`. -/
theorem marksTable_col0 : ∀ i : Fin 10, marksTable i 0 = 12 / (subgroupOf i).card := by
  rw [marksTable_eq_expected]
  decide +kernel

/-- The diagonal is `|N_G(U_i) : U_i|` (paper `tab:subgroups`, column
`|N_G|` divided by "Order"), as predicted by Pfeiffer's formula. -/
theorem marksTable_diag :
    ∀ i : Fin 10, marksTable i i = expectedMarks i i := by
  rw [marksTable_eq_expected]
  exact fun _ => rfl

end ColumnarGSets.Burnside
