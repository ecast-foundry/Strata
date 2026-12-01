module

public import ColumnarGSets.Instances.Square.Spec
public import ColumnarGSets.Alphabets.RowOrbits
public meta import ColumnarGSets.Instances.Square.Spec
public meta import ColumnarGSets.Alphabets.RowOrbits

/-!
# Illustrative options on the square cell

Four options for the square cell with vertical buckling, chosen to exercise
what distinguishes `D₄` from `S₄` (they are illustrations, not physical
input): two atoms on **adjacent** or on **diagonal** corners, planar
(`+j, +j`) or buckled (`+j, −j`), the other two corners empty.

| option | base row | `q` |
|---|---|---|
| adjacent, planar | `[+j, +j, 0, 0]` | 4 |
| diagonal, planar | `[+j, 0, +j, 0]` | 2 |
| adjacent, buckled | `[+j, −j, 0, 0]` | 8 |
| diagonal, buckled | `[+j, 0, −j, 0]` | 4 |

## Main results

- `card_*`: the values of `q`.
- **`diag_not_adj`**: the adjacent and diagonal planar rows have the same
  multiset of tokens but lie in different orbits: Theorem 3.10 fails on a
  concrete row (cf. `square_cols_not_complete`). Under `S₄` they would be
  one orbit; under `D₄` "adjacent" and "diagonal" are distinct
  configurations.
- `orbits_*`: closed forms of `16 · |X_n / G|` for every `n ≥ 2`, from the
  profiles (`FlipSpec.burnside_profile`).
- `profile_adjP_eq_diagB`: the adjacent-planar and diagonal-buckled options
  have the same profile, hence the same number of orbits for every `n`;
  they are nevertheless never isomorphic `G`-sets
  (`not_chainsEquiv_adjP_diagB`, `Instances/Square/NonIso.lean`).

## References

- Paper §3 `subsec:further-instances`.
-/

@[expose] public section

namespace ColumnarGSets.Instances.Square

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Instances.JAM ColumnarGSets.Alphabets

/-! ## The options -/

/-- Adjacent, planar: `[+j, +j, 0, 0]`. -/
abbrev adjP : RowSystem (sqPlanar Unit).toSpec :=
  RowSystem.generated ((({![.pos (), .pos (), .zero, .zero]} : Finset (sqPlanar Unit).toSpec.Row)) : Set _)
/-- Diagonal, planar: `[+j, 0, +j, 0]`. -/
abbrev diagP : RowSystem (sqPlanar Unit).toSpec :=
  RowSystem.generated ((({![.pos (), .zero, .pos (), .zero]} : Finset (sqPlanar Unit).toSpec.Row)) : Set _)
/-- Adjacent, buckled: `[+j, −j, 0, 0]`. -/
abbrev adjB : RowSystem (sqBuckled Unit).toSpec :=
  RowSystem.generated ((({![.pos (), .neg (), .zero, .zero]} : Finset (sqBuckled Unit).toSpec.Row)) : Set _)
/-- Diagonal, buckled: `[+j, 0, −j, 0]`. -/
abbrev diagB : RowSystem (sqBuckled Unit).toSpec :=
  RowSystem.generated ((({![.pos (), .zero, .neg (), .zero]} : Finset (sqBuckled Unit).toSpec.Row)) : Set _)

theorem card_adjP : (Finset.univ.filter (· ∈ adjP)).card = 4 := by native_decide
theorem card_diagP : (Finset.univ.filter (· ∈ diagP)).card = 2 := by native_decide
theorem card_adjB : (Finset.univ.filter (· ∈ adjB)).card = 8 := by native_decide
theorem card_diagB : (Finset.univ.filter (· ∈ diagB)).card = 4 := by native_decide

/-- A plain row as a row of the planar square spec. -/
def sqRow (w : Fin 4 → Token Unit) : (sqPlanar Unit).toSpec.Row := w

/-- **Theorem 3.10 fails on a concrete row**: the diagonal row
`[+j, 0, +j, 0]` has the same tokens as the adjacent row `[+j, +j, 0, 0]`
but is not in its orbit. -/
theorem diag_not_adj :
    tokens (sqRow ![.pos (), .zero, .pos (), .zero]) =
      tokens (sqRow ![.pos (), .pos (), .zero, .zero]) ∧
    sqRow ![.pos (), .zero, .pos (), .zero] ∉ adjP := by
  native_decide

/-! ## Profiles and orbit counts -/

/-- The profile shared by the adjacent-planar and diagonal-buckled options. -/
abbrev profileAdj : Multiset (Bool × ℕ × ℕ) :=
  {(true, 4, 4), (true, 0, 0), (true, 0, 4), (true, 0, 0), (true, 2, 4), (true, 0, 4),
   (true, 2, 4), (true, 0, 4),
   (false, 4, 4), (false, 0, 0), (false, 0, 4), (false, 0, 0), (false, 2, 4), (false, 0, 4),
   (false, 2, 4), (false, 0, 4)}

theorem profile_adjP :
    (Finset.univ : Finset (sqPlanar Unit).G).val.map ((sqPlanar Unit).profile adjP) =
      profileAdj := by
  native_decide

theorem profile_diagB :
    (Finset.univ : Finset (sqBuckled Unit).G).val.map ((sqBuckled Unit).profile diagB) =
      profileAdj := by
  native_decide

theorem profile_diagP :
    (Finset.univ : Finset (sqPlanar Unit).G).val.map ((sqPlanar Unit).profile diagP) =
      {(true, 2, 2), (true, 0, 2), (true, 2, 2), (true, 0, 2), (true, 2, 2), (true, 0, 2),
       (true, 2, 2), (true, 0, 2),
       (false, 2, 2), (false, 0, 2), (false, 2, 2), (false, 0, 2), (false, 2, 2), (false, 0, 2),
       (false, 2, 2), (false, 0, 2)} := by
  native_decide

theorem profile_adjB :
    (Finset.univ : Finset (sqBuckled Unit).G).val.map ((sqBuckled Unit).profile adjB) =
      {(true, 8, 8), (true, 0, 0), (true, 0, 8), (true, 0, 0), (true, 0, 8), (true, 0, 8),
       (true, 0, 8), (true, 0, 8),
       (false, 0, 8), (false, 0, 0), (false, 0, 8), (false, 0, 0), (false, 4, 8), (false, 0, 8),
       (false, 4, 8), (false, 0, 8)} := by
  native_decide

/-- Adjacent-planar and diagonal-buckled: **same profile**, hence the same
number of orbits for every `n`. -/
theorem profile_adjP_eq_diagB :
    (Finset.univ : Finset (sqPlanar Unit).G).val.map ((sqPlanar Unit).profile adjP) =
      (Finset.univ : Finset (sqBuckled Unit).G).val.map ((sqBuckled Unit).profile diagB) := by
  rw [profile_adjP, profile_diagB]

variable (n : ℕ) (hn : 2 ≤ n)
include hn

lemma zp : (0 : ℕ) ^ n = 0 := zero_pow (by omega)
lemma zph : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)

/-- **Adjacent, planar** (and diagonal, buckled). -/
theorem orbits_adjP :
    Nat.card (Quotient (MulAction.orbitRel (sqPlanar Unit).G (adjP.chains n))) * 16 =
      4 ^ n + 2 * 2 ^ n + 4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2)) := by
  have h := (sqPlanar Unit).burnside_profile adjP n
  rw [card_P, profile_adjP] at h
  rw [show 16 = 2 * 8 from rfl, h]
  simp [FlipSpec.fixOfProfile, zp n hn, zph n hn]
  ring

/-- **Diagonal, buckled**: the same count as adjacent, planar. -/
theorem orbits_diagB :
    Nat.card (Quotient (MulAction.orbitRel (sqBuckled Unit).G (diagB.chains n))) * 16 =
      4 ^ n + 2 * 2 ^ n + 4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2)) := by
  have h := (sqBuckled Unit).burnside_profile diagB n
  rw [card_P, profile_diagB] at h
  rw [show 16 = 2 * 8 from rfl, h]
  simp [FlipSpec.fixOfProfile, zp n hn, zph n hn]
  ring

/-- **Diagonal, planar.** -/
theorem orbits_diagP :
    Nat.card (Quotient (MulAction.orbitRel (sqPlanar Unit).G (diagP.chains n))) * 16 =
      4 * 2 ^ n + 4 * (2 ^ (n / 2) * 2 ^ (n % 2)) + 4 * (2 ^ (n / 2) * 0 ^ (n % 2)) := by
  have h := (sqPlanar Unit).burnside_profile diagP n
  rw [card_P, profile_diagP] at h
  rw [show 16 = 2 * 8 from rfl, h]
  simp [FlipSpec.fixOfProfile, zp n hn]
  ring

/-- **Adjacent, buckled.** -/
theorem orbits_adjB :
    Nat.card (Quotient (MulAction.orbitRel (sqBuckled Unit).G (adjB.chains n))) * 16 =
      8 ^ n + 4 * (8 ^ (n / 2) * 0 ^ (n % 2)) + 2 * (8 ^ (n / 2) * 4 ^ (n % 2)) := by
  have h := (sqBuckled Unit).burnside_profile adjB n
  rw [card_P, profile_adjB] at h
  rw [show 16 = 2 * 8 from rfl, h]
  simp [FlipSpec.fixOfProfile, zp n hn, zph n hn]
  ring

end ColumnarGSets.Instances.Square
