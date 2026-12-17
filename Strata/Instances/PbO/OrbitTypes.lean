module

public import Strata.Instances.PbO.Stacks
public import Strata.Instances.Square.Subgroups
public import Strata.Alphabets.FlipMarks
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Symmetry types of FeSe-type and Janus stacks

The **type** of a stack is its full symmetry group: the stabilizer, up to
conjugation. On the PbO-type cell with vertical slots the scaffold (order 64)
acts through the group of the square cell, `D₄ × ⟨m_z⟩` (order 16), so every
stabilizer is the preimage of one of the 27 classes `V₀, …, V₂₆` of that group
(`stabilizer_eq_comap`), and its table of marks (`Square.sqMarkTable`) gives
the number of stacks of each type, for every `n ≥ 1`.

**Eight types occur**, the same for FeSe-type and Janus layers. The last
column is the space group of the slab, identified outside Lean (spglib, on the
111 FeSe-type stacks with `n ≤ 5` and the 362 Janus stacks with `n ≤ 4`: one
space group per type). The preimage of `Vᵢ` has order `4 · |Vᵢ|`, the order
of the point group.

| class | generators in `D₄ × ⟨m_z⟩` | turns the stack over? | slab |
|---|---|---|---|
| `V0` | none | no | Pmm2 |
| `V1` | `v` | yes | Pmmm |
| `V3` | `r² v` (the `n`-glide) | yes | Pmmn |
| `V4` | `s` | no | P4mm |
| `V5` | `s v` | yes | P-4m2 |
| `V7` | `s r v` (an axial glide) | yes | Pmma |
| `V9` | `v`, `s` | yes | P4/mmm |
| `V17` | `r² v`, `s` | yes | P4/nmm |

Here `s = sr 0` is the symmetry of the small square that fixes two opposite
sites. In `V3`, `V7` and `V17` the operation that turns the stack over
permutes the sites without fixing any: a reflection followed by half a
lattice translation, a **non-symmorphic** element.

The stacks of types `V0` and `V4` are polar: they form pairs under the flip
(`Instances/PbO/Chirality.lean`). An odd Janus stack is always one of these
(`types_janus_odd`).

## Main definitions

- `feseSqRows`, `janusSqRows`: the two options over the square-cell group.
- `vType i`: the preimage of `Vᵢ` in the scaffold.
- `vMult R n i`: the number of stacks of type `vType i`.

## Main results

- `pullRows_rowsOf`: the rows of the scaffold are those of the square cell.
- `marks_fese`, `marks_janus`: the marks of the 27 classes, for every `n`.
- `sqMult_of_marks`: the eight multiplicities from eight marks.
- **`types_fese`**, **`types_janus`**: the number of stacks of each type.
- **`vMult_eq`**: these are the types under the scaffold (order 64).
- `card_ker_toSq`: the kernel of the projection has order 4.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.PbO

open Strata.Framework Strata.Alphabets MulAction

/-- The orbit of a row under the scaffold is its orbit under the group of the
square cell. -/
theorem pullRows_rowsOf (b : (vSpec (Fin 3)).Row) :
    pullRows (ColumnarSpec.rowsOf (S := (vSqSpec (Fin 3)).toSpec) b) = ColumnarSpec.rowsOf b := by
  ext w
  refine Iff.trans (ColumnarSpec.mem_rowsOf (S := (vSqSpec (Fin 3)).toSpec) (b := b) (w := w))
    (Iff.trans ?_ ColumnarSpec.mem_rowsOf.symm)
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := toSquare_surjective x
    exact ⟨g, (row_smul_eq g b).trans hx⟩
  · rintro ⟨g, hg⟩
    exact ⟨toSq (Fin 3) g, (row_smul_eq g b).symm.trans hg⟩

/-- The FeSe-type rows over the group of the square cell. -/
abbrev feseSqRows : RowSystem (vSqSpec (Fin 3)).toSpec :=
  ColumnarSpec.rowsOf (S := (vSqSpec (Fin 3)).toSpec) feseRow

theorem pullRows_fese : pullRows feseSqRows = feseRows := pullRows_rowsOf feseRow

instance (n : ℕ) : MulAction Square.GS (feseSqRows.chains n) :=
  inferInstanceAs (MulAction (vSqSpec (Fin 3)).G _)

/-- The Janus rows over the group of the square cell. -/
abbrev janusSqRows : RowSystem (vSqSpec (Fin 3)).toSpec :=
  ColumnarSpec.rowsOf (S := (vSqSpec (Fin 3)).toSpec) janusRow

theorem pullRows_janus : pullRows janusSqRows = janusRows := pullRows_rowsOf janusRow

instance (n : ℕ) : MulAction Square.GS (janusSqRows.chains n) :=
  inferInstanceAs (MulAction (vSqSpec (Fin 3)).G _)

/-! ## Marks of the 27 classes -/

/-- Row triples of the FeSe rows: `(Vⱼ keeps the layers?, β_R(Vⱼ), β_R(Vⱼ ∩ G⁺))`. -/
def tableFeSe : List (Bool × ℕ × ℕ) :=
  [(true, 4, 4), (false, 0, 4), (true, 0, 0), (false, 4, 4), (true, 2, 2), (false, 2, 4),
   (true, 0, 0), (false, 0, 4), (false, 0, 0), (false, 0, 2), (false, 0, 0), (true, 0, 0),
   (false, 0, 0), (true, 0, 0), (false, 0, 0), (true, 0, 0), (false, 0, 0), (false, 2, 2),
   (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (true, 0, 0), (false, 0, 0),
   (false, 0, 0), (false, 0, 0), (false, 0, 0)]

theorem rowTriple_fese : ∀ j : Fin 27,
    rowTripleOf feseSqRows (Square.sqRep j : Finset (vSqSpec (Fin 3)).G) =
      tableFeSe.getD j (false, 0, 0) := fun j =>
  (rowTripleOf_rowsOf (S := (vSqSpec (Fin 3)).toSpec) feseRow _).trans
    (by revert j; decide +kernel)

theorem marks_fese (j : Fin 27) (n : ℕ) :
    mark (Square.SqU j) (feseSqRows.chains n) =
      chainMarkOf (tableFeSe.getD j (false, 0, 0)) n :=
  (mark_chains_flip (F := vSqSpec (Fin 3)) feseSqRows (Square.SqU j) (Square.sqRep j)
    (fun _ => Iff.rfl) n).trans (by rw [rowTriple_fese])

/-- Row triples of the Janus rows: `(Vⱼ keeps the layers?, β_R(Vⱼ), β_R(Vⱼ ∩ G⁺))`. -/
def tableJanus : List (Bool × ℕ × ℕ) :=
  [(true, 8, 8), (false, 0, 8), (true, 0, 0), (false, 0, 8), (true, 4, 4), (false, 0, 8),
   (true, 0, 0), (false, 0, 8), (false, 0, 0), (false, 0, 4), (false, 0, 0), (true, 0, 0),
   (false, 0, 0), (true, 0, 0), (false, 0, 0), (true, 0, 0), (false, 0, 0), (false, 0, 4),
   (false, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0), (true, 0, 0), (false, 0, 0),
   (false, 0, 0), (false, 0, 0), (false, 0, 0)]

theorem rowTriple_janus : ∀ j : Fin 27,
    rowTripleOf janusSqRows (Square.sqRep j : Finset (vSqSpec (Fin 3)).G) =
      tableJanus.getD j (false, 0, 0) := fun j =>
  (rowTripleOf_rowsOf (S := (vSqSpec (Fin 3)).toSpec) janusRow _).trans
    (by revert j; decide +kernel)

theorem marks_janus (j : Fin 27) (n : ℕ) :
    mark (Square.SqU j) (janusSqRows.chains n) =
      chainMarkOf (tableJanus.getD j (false, 0, 0)) n :=
  (mark_chains_flip (F := vSqSpec (Fin 3)) janusSqRows (Square.SqU j) (Square.sqRep j)
    (fun _ => Iff.rfl) n).trans (by rw [rowTriple_janus])

/-! ## The number of stacks of each type -/

/-- The eight classes that occur as stabilizers of stacks. -/
def stackTypes : Finset (Fin 27) := {0, 1, 3, 4, 5, 7, 9, 17}

/-- **The eight types from eight marks.** Every other class contains a
conjugate of `V2 = ⟨r²⟩` or of `V6 = ⟨s r⟩`, so if these two fix no point, only
the eight types of `stackTypes` occur, and their multiplicities solve a
triangular system. -/
theorem sqMult_of_marks (X : Type) [MulAction Square.GS X] [Finite X]
    (h2 : mark (Square.SqU 2) X = 0) (h6 : mark (Square.SqU 6) X = 0) :
    let a := Square.sqMult X
    (∀ i ∉ stackTypes, a i = 0) ∧
    16 * a 0 + 8 * (a 1 + a 3 + a 4 + a 5 + a 7) + 4 * (a 9 + a 17) = mark (Square.SqU 0) X ∧
    8 * a 1 + 4 * a 9 = mark (Square.SqU 1) X ∧
    8 * a 3 + 4 * a 17 = mark (Square.SqU 3) X ∧
    4 * a 4 + 2 * (a 9 + a 17) = mark (Square.SqU 4) X ∧
    4 * a 5 + 2 * (a 9 + a 17) = mark (Square.SqU 5) X ∧
    4 * a 7 = mark (Square.SqU 7) X ∧
    2 * a 9 = mark (Square.SqU 9) X ∧
    2 * a 17 = mark (Square.SqU 17) X := by
  intro a
  have hM : ∀ i ∉ stackTypes, Square.sqMarkTable i 2 ≠ 0 ∨ Square.sqMarkTable i 6 ≠ 0 := by
    decide +kernel
  have hz : ∀ i ∉ stackTypes, a i = 0 := by
    intro i hi
    rw [Square.sq_marks_system, Finset.sum_eq_zero_iff] at h2 h6
    rcases hM i hi with h | h
    · exact (Nat.mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_right h
    · exact (Nat.mul_eq_zero.1 (h6 i (Finset.mem_univ i))).resolve_right h
  have e : ∀ j, mark (Square.SqU j) X = ∑ i ∈ stackTypes, a i * Square.sqMarkTable i j := fun j => by
    rw [Square.sq_marks_system]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [show Square.sqMult X i = 0 from hz i hi, zero_mul]).symm
  have e' : ∀ j, mark (Square.SqU j) X = a 0 * Square.sqMarkTable 0 j +
      (a 1 * Square.sqMarkTable 1 j + (a 3 * Square.sqMarkTable 3 j +
      (a 4 * Square.sqMarkTable 4 j + (a 5 * Square.sqMarkTable 5 j +
      (a 7 * Square.sqMarkTable 7 j + (a 9 * Square.sqMarkTable 9 j +
      a 17 * Square.sqMarkTable 17 j)))))) := fun j => by
    rw [e, stackTypes, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have col : ∀ j c, (Square.sqMarkTable 0 j, Square.sqMarkTable 1 j, Square.sqMarkTable 3 j,
      Square.sqMarkTable 4 j, Square.sqMarkTable 5 j, Square.sqMarkTable 7 j,
      Square.sqMarkTable 9 j, Square.sqMarkTable 17 j) = c →
      mark (Square.SqU j) X = a 0 * c.1 + (a 1 * c.2.1 + (a 3 * c.2.2.1 + (a 4 * c.2.2.2.1 +
        (a 5 * c.2.2.2.2.1 + (a 7 * c.2.2.2.2.2.1 + (a 9 * c.2.2.2.2.2.2.1 +
        a 17 * c.2.2.2.2.2.2.2)))))) := by
    rintro j c rfl
    exact e' j
  have c0 := col 0 (16, 8, 8, 8, 8, 8, 4, 4) rfl
  have c1 := col 1 (0, 8, 0, 0, 0, 0, 4, 0) rfl
  have c3 := col 3 (0, 0, 8, 0, 0, 0, 0, 4) rfl
  have c4 := col 4 (0, 0, 0, 4, 0, 0, 2, 2) rfl
  have c5 := col 5 (0, 0, 0, 0, 4, 0, 2, 2) rfl
  have c7 := col 7 (0, 0, 0, 0, 0, 4, 0, 0) rfl
  have c9 := col 9 (0, 0, 0, 0, 0, 0, 2, 0) rfl
  have c17 := col 17 (0, 0, 0, 0, 0, 0, 0, 2) rfl
  clear_value a
  dsimp only at c0 c1 c3 c4 c5 c7 c9 c17
  refine ⟨hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c0]; ring
  · rw [c1]; ring
  · rw [c3]; ring
  · rw [c4]; ring
  · rw [c5]; ring
  · rw [c7]; ring
  · rw [c9]; ring
  · rw [c17]; ring

/-- **Types of the FeSe-type stacks** (`n ≥ 1`): for `n = 2, 3, 4` the
multiplicities of `V0, V1, V3, V4, V5, V7, V9, V17` are `0,0,0,0,0,1,1,1`,
`2,0,1,1,1,0,0,2`, `10,1,1,2,2,4,2,2`. -/
theorem types_fese (n : ℕ) (hn : n ≠ 0) :
    let a := Square.sqMult (feseSqRows.chains n)
    (∀ i ∉ stackTypes, a i = 0) ∧
    16 * a 0 + 8 * (a 1 + a 3 + a 4 + a 5 + a 7) + 4 * (a 9 + a 17) = 4 ^ n ∧
    8 * a 1 + 4 * a 9 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧
    8 * a 3 + 4 * a 17 = 4 ^ (n / 2) * 4 ^ (n % 2) ∧
    4 * a 4 + 2 * (a 9 + a 17) = 2 ^ n ∧
    4 * a 5 + 2 * (a 9 + a 17) = 4 ^ (n / 2) * 2 ^ (n % 2) ∧
    4 * a 7 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧
    2 * a 9 = 2 ^ (n / 2) * 0 ^ (n % 2) ∧
    2 * a 17 = 2 ^ (n / 2) * 2 ^ (n % 2) := by
  obtain ⟨hz, h0, h1, h3, h4, h5, h7, h9, h17⟩ := sqMult_of_marks (feseSqRows.chains n)
    ((marks_fese 2 n).trans (zero_pow hn)) ((marks_fese 6 n).trans (zero_pow hn))
  exact ⟨hz, h0.trans (marks_fese 0 n), h1.trans (marks_fese 1 n), h3.trans (marks_fese 3 n),
    h4.trans (marks_fese 4 n), h5.trans (marks_fese 5 n), h7.trans (marks_fese 7 n),
    h9.trans (marks_fese 9 n), h17.trans (marks_fese 17 n)⟩

/-- **Types of the Janus stacks** (`n ≥ 1`): for `n = 2, 3, 4` the
multiplicities of `V0, V1, V3, V4, V5, V7, V9, V17` are `1,0,0,2,0,2,2,2`,
`24,0,0,16,0,0,0,0`, `208,4,4,56,8,16,8,8`. -/
theorem types_janus (n : ℕ) (hn : n ≠ 0) :
    let a := Square.sqMult (janusSqRows.chains n)
    (∀ i ∉ stackTypes, a i = 0) ∧
    16 * a 0 + 8 * (a 1 + a 3 + a 4 + a 5 + a 7) + 4 * (a 9 + a 17) = 8 ^ n ∧
    8 * a 1 + 4 * a 9 = 8 ^ (n / 2) * 0 ^ (n % 2) ∧
    8 * a 3 + 4 * a 17 = 8 ^ (n / 2) * 0 ^ (n % 2) ∧
    4 * a 4 + 2 * (a 9 + a 17) = 4 ^ n ∧
    4 * a 5 + 2 * (a 9 + a 17) = 8 ^ (n / 2) * 0 ^ (n % 2) ∧
    4 * a 7 = 8 ^ (n / 2) * 0 ^ (n % 2) ∧
    2 * a 9 = 4 ^ (n / 2) * 0 ^ (n % 2) ∧
    2 * a 17 = 4 ^ (n / 2) * 0 ^ (n % 2) := by
  obtain ⟨hz, h0, h1, h3, h4, h5, h7, h9, h17⟩ := sqMult_of_marks (janusSqRows.chains n)
    ((marks_janus 2 n).trans (zero_pow hn)) ((marks_janus 6 n).trans (zero_pow hn))
  exact ⟨hz, h0.trans (marks_janus 0 n), h1.trans (marks_janus 1 n), h3.trans (marks_janus 3 n),
    h4.trans (marks_janus 4 n), h5.trans (marks_janus 5 n), h7.trans (marks_janus 7 n),
    h9.trans (marks_janus 9 n), h17.trans (marks_janus 17 n)⟩

/-- **Odd Janus stacks are polar**: only the types `V0` and `V4`, which do not
turn the stack over, occur. -/
theorem types_janus_odd (n : ℕ) (hodd : n % 2 = 1) (i : Fin 27) (h0 : i ≠ 0) (h4 : i ≠ 4) :
    Square.sqMult (janusSqRows.chains n) i = 0 := by
  obtain ⟨hz, -, h1, h3, -, h5, h7, h9, h17⟩ := types_janus n (by omega)
  simp only [hodd, pow_one, mul_zero] at h1 h3 h5 h7 h9 h17
  by_cases hi : i ∈ stackTypes
  · simp only [stackTypes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · omega
    · omega
    · exact absurd rfl h4
    all_goals omega
  · exact hz i hi

/-! ## The types under the scaffold -/

/-- The preimage of `Vᵢ` in the group of the scaffold. -/
def vType (i : Fin 27) : Subgroup (vSpec (Fin 3)).G := (Square.SqU i).comap (toSq (Fin 3))

/-- The number of `n`-layer stacks whose stabilizer in the scaffold is
conjugate to `vType i`. -/
noncomputable def vMult (R : RowSystem (vSpec (Fin 3))) (n : ℕ) (i : Fin 27) : ℕ :=
  Nat.card {O : Quotient (orbitRel (vSpec (Fin 3)).G (R.chains n)) //
    ∃ g, stabilizer (vSpec (Fin 3)).G O.out = (vType i).map (MulAut.conj g).toMonoidHom}

/-- **The types under the scaffold are the types under the square cell.** -/
theorem vMult_eq (R : RowSystem (vSqSpec (Fin 3)).toSpec) (n : ℕ) (i : Fin 27) :
    letI : MulAction Square.GS (R.chains n) := inferInstanceAs (MulAction (vSqSpec (Fin 3)).G _)
    vMult (pullRows R) n i = Square.sqMult (R.chains n) i :=
  letI : MulAction Square.GS (R.chains n) := inferInstanceAs (MulAction (vSqSpec (Fin 3)).G _)
  card_type_comap (G := (vSpec (Fin 3)).G) (H := Square.GS) (hc := Square.sq_subgroup_classification)
    (toSq (Fin 3)) toSquare_surjective
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun g _ => Subtype.ext (ColumnarSpec.Chain.ext fun _ _ =>
      DFunLike.congr_fun (configPerm_eq (Fin 3) g.2) _))
    (fun _ _ _ h => Square.sq_classification_unique h) i

/-- Four elements of the scaffold fix every site and keep the layers: the
point group `mm2`, which every stack has. -/
theorem card_ker_toSq : Fintype.card {g : G // toSquare g = 1} = 4 := by decide +kernel

end Strata.Instances.PbO
