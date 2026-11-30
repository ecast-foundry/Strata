module

public import ColumnarGSets.Core.Chain
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Algebra.Group.Prod

/-!
# Spec: the data of a columnar `G`-set

This module introduces `ColumnarSpec`, the data that determines a
columnar `G`-set (paper §3, `def:alphabet`, `def:columnar`), with a
**general column group** `P`: any group acting on the `r` sites through a
homomorphism `P →* Equiv.Perm (Fin r)`. The fully symmetric case
`P = S_r` (JAM, `r = 3`) is the special case in which this homomorphism
is surjective (`ColumnarSpec.FullySymmetric`).

A layered material is described by:

- an alphabet `A` of atoms / tokens;
- `r` sites per layer (Wyckoff positions), indexed by `Fin r`;
- a column group `P`, the symmetries of the layer, acting on the sites
  (`S₃` for the honeycomb, `D₄ ≤ S₄` for a square cell, `D₂ ≤ S₄` for a
  rectangular cell);
- a layer group `K`, acting on the layer indices `Fin k` (e.g. reversal
  of the stacking order) and on the atoms (e.g. the sign flip of buckled
  options).

A chain of `k` layers is a `k × r` matrix over `A` (`Core.Chain A r k`),
and `G = P × K` acts on it by
`(p, h) • c = fun i j => h • c (h⁻¹ • i) (p⁻¹ • j)`.

## Main definitions

- `ColumnarSpec`: the data `(A, r, P, K)` and the three actions
  `colAct : P →* Perm (Fin r)`, `atomAct : K →* Perm A`,
  `layerAct k : K →* Perm (Fin k)`.
- `ColumnarSpec.Chain S k`: chains of `k` layers for the spec `S` (a type
  synonym of `Core.Chain S.A S.r k`, so that several specs over the same
  alphabet carry different actions without instance clashes).
- `MulAction (S.P × S.K) (S.Chain k)`: the action of `G = P × K`.
- `ColumnarSpec.FullySymmetric S`: `colAct` is surjective (`P` realizes
  all of `S_r`).
- `ColumnarSpec.symmetric`: the fully symmetric spec with
  `P = Equiv.Perm (Fin r)` and `colAct = id`.
- `RowSystem S`: a set of valid rows closed under `P` and `K`
  (paper `def:alphabet`).
- `RowSystem.chains R k`: the valid chains, as a `SubMulAction`
  (paper `X_{r,k} = (Σ_r)^k`).

## Main results

- `ColumnarSpec.smul_apply`: the action, entrywise.
- `ColumnarSpec.smul_comm_factors`: the factors `P` and `K` commute
  (paper `lem:commute`).
- `ColumnarSpec.column_smul`: the column view of the action: the `j`-th
  column of `g • c` is the `K`-image of the `(colAct p)⁻¹ j`-th column of
  `c`. Under `P` alone, columns are only relabelled.
- `ColumnarSpec.symmetric_fullySymmetric`.

## Implementation notes

**Homomorphisms instead of typeclass instances.** `Core/Action.lean`
takes `[MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]`.
With instances, PL and BU (same alphabet, different `K`-action on atoms)
cannot coexist. Here the actions are *data* in a structure, so the
material variants are *values* of type `ColumnarSpec`. See ADR-0015.

**`layerAct` is indexed by `k`.** The spec does not fix the number of
layers: the same material is studied for every `k`, so the action of `K`
on the layers is given for every `k` (for JAM: `Fin.revPerm` for the
generator `v`).

**`colAct` need not be injective nor surjective.** Non-surjective: the
geometric symmetries of a square cell are 8 of the 24 permutations of the
corners. Non-injective: an abstract symmetry group may act trivially on
some site configuration. Only `FullySymmetric` results (paper Thm 3.10,
`thm:colms`) need surjectivity.

**Validity is closed under `P` as well as `K`.** The paper's
`def:alphabet` only states closure under `K`; closure under `P` is
implicit there because the JAM row sets are closed under all of `S₃`.
For `P < S_r` it must be required explicitly, otherwise `G` does not act
on the valid chains.

## References

- Paper §3, `def:alphabet`, `def:columnar`, `rem:P-vs-Sr`, `lem:commute`,
  `subsec:further-instances` (square, rectangular, two-column cells).
- [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
- Related: `Core/Chain.lean` (the underlying matrix type),
  `Core/Action.lean` (the instance-based action this layer replaces).
-/

@[expose] public section

namespace ColumnarGSets.Framework

open ColumnarGSets.Core

/-- The data of a columnar `G`-set (paper `def:columnar`), with a general
column group `P`.

- `A`: the alphabet; `r`: the number of sites per layer.
- `P`: the column group, acting on the sites through `colAct`.
- `K`: the layer group, acting on the atoms through `atomAct` and on the
  layer indices of a `k`-layer chain through `layerAct k`. -/
structure ColumnarSpec where
  /-- The alphabet of atoms (tokens). -/
  A : Type
  /-- The number of sites (columns) per layer. -/
  r : ℕ
  /-- The column group: the symmetries of a single layer. -/
  P : Type
  /-- The layer group: stacking-order and atom symmetries. -/
  K : Type
  [instGroupP : Group P]
  [instGroupK : Group K]
  /-- The action of `P` on the sites. -/
  colAct : P →* Equiv.Perm (Fin r)
  /-- The action of `K` on the atoms (trivial for planar options, the
  sign flip for buckled ones). -/
  atomAct : K →* Equiv.Perm A
  /-- The action of `K` on the layers of a `k`-layer chain (for JAM, the
  generator reverses the stacking order). -/
  layerAct : (k : ℕ) → K →* Equiv.Perm (Fin k)

attribute [instance] ColumnarSpec.instGroupP ColumnarSpec.instGroupK

namespace ColumnarSpec

variable (S : ColumnarSpec) {k : ℕ}

/-- The chains of `k` layers of the spec `S`: `k × r` matrices over
`S.A`. A type synonym of `Core.Chain S.A S.r k`, which carries the action
of `S.P × S.K` determined by `S`. -/
def Chain (k : ℕ) : Type := Core.Chain S.A S.r k

instance [Fintype S.A] : Fintype (S.Chain k) :=
  inferInstanceAs (Fintype (Core.Chain S.A S.r k))

/-- The underlying matrix of a chain: `c.rows i j` is the atom at layer
`i` and site `j`. -/
def Chain.rows {S : ColumnarSpec} (c : S.Chain k) : Fin k → Fin S.r → S.A :=
  Core.Chain.rows c

/-- Build a chain from its matrix. -/
def Chain.mk {S : ColumnarSpec} (f : Fin k → Fin S.r → S.A) : S.Chain k :=
  (⟨f⟩ : Core.Chain S.A S.r k)

@[simp] lemma Chain.rows_mk {S : ColumnarSpec} (f : Fin k → Fin S.r → S.A) :
    (Chain.mk f : S.Chain k).rows = f := rfl

@[ext] lemma Chain.ext {S : ColumnarSpec} {c d : S.Chain k}
    (h : ∀ i j, c.rows i j = d.rows i j) : c = d :=
  Core.Chain.ext (funext fun i => funext fun j => h i j)

/-- The `j`-th column of a chain: the `k` atoms at site `j`. -/
def Chain.column {S : ColumnarSpec} (c : S.Chain k) (j : Fin S.r) : Fin k → S.A :=
  fun i => c.rows i j

/-- The action of `G = P × K` on chains (paper `def:columnar`):
`(p, h) • c = fun i j => h • c (h⁻¹ • i) (p⁻¹ • j)`. Columns are permuted
by `p`; layers are permuted and atoms transformed by `h`. -/
instance : MulAction (S.P × S.K) (S.Chain k) where
  smul g c := Chain.mk fun i j =>
    S.atomAct g.2 (c.rows ((S.layerAct k g.2)⁻¹ i) ((S.colAct g.1)⁻¹ j))
  one_smul c := by
    ext i j
    show S.atomAct 1 (c.rows ((S.layerAct k 1)⁻¹ i) ((S.colAct 1)⁻¹ j)) = c.rows i j
    simp
  mul_smul g h c := by
    ext i j
    show S.atomAct (g.2 * h.2)
        (c.rows ((S.layerAct k (g.2 * h.2))⁻¹ i) ((S.colAct (g.1 * h.1))⁻¹ j))
      = S.atomAct g.2 (S.atomAct h.2
          (c.rows ((S.layerAct k h.2)⁻¹ ((S.layerAct k g.2)⁻¹ i))
            ((S.colAct h.1)⁻¹ ((S.colAct g.1)⁻¹ j))))
    simp [Equiv.Perm.mul_apply]

@[simp] lemma smul_apply (g : S.P × S.K) (c : S.Chain k) (i : Fin k) (j : Fin S.r) :
    (g • c).rows i j =
      S.atomAct g.2 (c.rows ((S.layerAct k g.2)⁻¹ i) ((S.colAct g.1)⁻¹ j)) :=
  rfl

/-- **The two factors commute** (paper `lem:commute`): permuting columns
and then applying `h ∈ K` is the same as the other way round. -/
lemma smul_comm_factors (p : S.P) (h : S.K) (c : S.Chain k) :
    ((p, 1) : S.P × S.K) • (((1, h) : S.P × S.K) • c)
      = ((1, h) : S.P × S.K) • (((p, 1) : S.P × S.K) • c) := by
  rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul,
    one_mul, mul_one]

/-- **Column view of the action.** The `j`-th column of `(p, h) • c` is
obtained from the `(colAct p)⁻¹ j`-th column of `c` by letting `h` act on
the layers and on the atoms. In particular `P` only relabels columns:
this is what makes the multiset of columns (for `P = S_r`), or more
generally the `P`-orbit of the tuple of columns, an orbit invariant
(paper `thm:colms`, `rem:P-general-thmcolms`). -/
lemma column_smul (g : S.P × S.K) (c : S.Chain k) (j : Fin S.r) :
    (g • c).column j =
      fun i => S.atomAct g.2 (c.column ((S.colAct g.1)⁻¹ j) ((S.layerAct k g.2)⁻¹ i)) :=
  rfl

/-- Under the column group alone, columns are only relabelled. -/
lemma column_smul_P (p : S.P) (c : S.Chain k) (j : Fin S.r) :
    (((p, 1) : S.P × S.K) • c).column j = c.column ((S.colAct p)⁻¹ j) := by
  funext i
  simp [column_smul]

/-- A spec is **fully symmetric** (paper `rem:P-vs-Sr`) if its column
group realizes every permutation of the sites, i.e. `colAct` is onto
`S_r`. This is the hypothesis of the column-multiset characterization
(paper `thm:colms`). JAM is fully symmetric; square and rectangular cells
are not. -/
def FullySymmetric : Prop := Function.Surjective S.colAct

/-- The fully symmetric spec over `r` sites: `P = S_r` acting naturally
on the sites. JAM is `symmetric (Token _) 3 (ℤ/2) atomAct layerAct`. -/
def symmetric (A : Type) (r : ℕ) (K : Type) [Group K]
    (atomAct : K →* Equiv.Perm A) (layerAct : (k : ℕ) → K →* Equiv.Perm (Fin k)) :
    ColumnarSpec where
  A := A
  r := r
  P := Equiv.Perm (Fin r)
  K := K
  colAct := MonoidHom.id _
  atomAct := atomAct
  layerAct := layerAct

lemma symmetric_fullySymmetric (A : Type) (r : ℕ) (K : Type) [Group K]
    (atomAct : K →* Equiv.Perm A) (layerAct : (k : ℕ) → K →* Equiv.Perm (Fin k)) :
    (symmetric A r K atomAct layerAct).FullySymmetric :=
  fun σ => ⟨σ, rfl⟩

end ColumnarSpec

/-- A **row system** for the spec `S` (paper `def:alphabet`): a set of
valid rows `Σ_r ⊆ A^r`, closed under the column group `P` and under the
atom action of `K`.

The closure under `P` is not stated in the paper (where it holds because
`P = S_r` and the JAM row sets are closed under all permutations); it is
required here so that `G` acts on the valid chains for any `P`. The
paper's coordinate-consistency condition is not needed for the action
and is not part of this structure. -/
structure RowSystem (S : ColumnarSpec) where
  /-- The valid rows. -/
  rows : Set (Fin S.r → S.A)
  /-- Closure under the column group. -/
  col_mem : ∀ (p : S.P) (w : Fin S.r → S.A), w ∈ rows →
    (fun j => w ((S.colAct p)⁻¹ j)) ∈ rows
  /-- Closure under the atom action of the layer group. -/
  atom_mem : ∀ (h : S.K) (w : Fin S.r → S.A), w ∈ rows →
    (fun j => S.atomAct h (w j)) ∈ rows

namespace RowSystem

variable {S : ColumnarSpec} (R : RowSystem S)

/-- The **valid chains** of `k` layers (paper `X_{r,k} = (Σ_r)^k`): the
chains all of whose rows are valid. They form a `G`-invariant subset, so
`G = P × K` acts on them. -/
def chains (k : ℕ) : SubMulAction (S.P × S.K) (S.Chain k) where
  carrier := {c | ∀ i, c.rows i ∈ R.rows}
  smul_mem' g c hc i := by
    have h1 := R.col_mem g.1 _ (hc ((S.layerAct k g.2)⁻¹ i))
    exact R.atom_mem g.2 _ h1

lemma mem_chains {k : ℕ} (c : S.Chain k) :
    c ∈ R.chains k ↔ ∀ i, c.rows i ∈ R.rows := Iff.rfl

end RowSystem

end ColumnarGSets.Framework
