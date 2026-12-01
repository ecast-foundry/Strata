module

public import ColumnarGSets.Burnside.SubgroupClasses
public import ColumnarGSets.Framework.SubgroupLattice

/-!
# A Cayley model of `G = S₃ × ℤ/2`

The elements of `GZ2` numbered `0, …, 11`, with the multiplication table and
the inverses stored as natural numbers (`Framework/SubgroupLattice.lean`):

| # | element | # | element |
|---|---------|---|---------|
| 0 | `e`        | 1 | `v`        |
| 2 | `(0 1)`    | 3 | `(0 1)v`   |
| 4 | `(0 2)`    | 5 | `(0 2)v`   |
| 6 | `(1 2)`    | 7 | `(1 2)v`   |
| 8 | `c`        | 9 | `cv`       |
| 10 | `c⁻¹`     | 11 | `c⁻¹v`    |

with `c = (0 1)(0 2)`. The table is checked against `GZ2` by the kernel
(`mul_spec`, `inv_spec`: 144 products and 12 inverses); the ten subgroup
representatives `U₁, …, U₁₀` are the masks `subgroupMask`
(`decode_subgroupMask`, `subgroupMask_isSubgroup`).

The table `T` was computed once by evaluation; its correctness does not
rest on that computation, only on `mul_spec`.
-/

@[expose] public section

namespace ColumnarGSets.Burnside

open ColumnarGSets.Framework.SubgroupLattice

/-! ## The 10 subgroup representatives as a `Fin 10`-indexed family -/

/-- The `i`-th subgroup representative `U_{i+1}` from
`Burnside/SubgroupClasses.lean` (paper `tab:subgroups`). -/
def subgroupOf : Fin 10 → Finset GZ2
  | ⟨0, _⟩ => U1
  | ⟨1, _⟩ => U2
  | ⟨2, _⟩ => U3
  | ⟨3, _⟩ => U4
  | ⟨4, _⟩ => U5
  | ⟨5, _⟩ => U6
  | ⟨6, _⟩ => U7
  | ⟨7, _⟩ => U8
  | ⟨8, _⟩ => U9
  | ⟨9, _⟩ => U10

/-! ## The model -/

/-- The elements of `GZ2` in the order of the model. -/
def gz2List : List GZ2 :=
  [(pId, 1), (pId, Multiplicative.ofAdd 1), (pSwap01, 1), (pSwap01, Multiplicative.ofAdd 1),
    (pSwap02, 1), (pSwap02, Multiplicative.ofAdd 1), (pSwap12, 1),
    (pSwap12, Multiplicative.ofAdd 1), (pCyc, 1), (pCyc, Multiplicative.ofAdd 1),
    (pCycInv, 1), (pCycInv, Multiplicative.ofAdd 1)]

/-- The element number `a` (and `1` past the end). -/
def gz2Elt (a : ℕ) : GZ2 := gz2List.getD a 1

/-- The multiplication table: entry `12a + b` (4 bits) is the number of
`gz2Elt a * gz2Elt b`. -/
def gz2Table : ℕ :=
  132364706044231166367173891255810223270678421575640214239211382282953645783188963565064448162845592845764426625421678378245634591742665038997023831247330367688305417259332112

/-- The inverses: entry `a` (4 bits) is the number of `(gz2Elt a)⁻¹`. -/
def gz2InvTable : ℕ := 167926616568336

/-- The number of a product. -/
def gz2Mul (a b : ℕ) : ℕ := tableMul 12 4 gz2Table a b

/-- The number of an inverse. -/
def gz2Inv (a : ℕ) : ℕ := (gz2InvTable >>> (4 * a)) % 2 ^ 4

theorem gz2_mul_spec : ∀ a < 12, ∀ b < 12,
    gz2Mul a b < 12 ∧ gz2Elt (gz2Mul a b) = gz2Elt a * gz2Elt b := by
  decide +kernel

theorem gz2_inv_spec : ∀ a < 12, gz2Inv a < 12 ∧ gz2Elt (gz2Inv a) = (gz2Elt a)⁻¹ := by
  decide +kernel

theorem gz2_surj : ∀ g : GZ2, ∃ a < 12, gz2Elt a = g := by
  decide +kernel

theorem gz2_inj : ∀ a < 12, ∀ b < 12, gz2Elt a = gz2Elt b → a = b := by
  decide +kernel

/-- **The Cayley model of `S₃ × ℤ/2`.** -/
def gz2Model : CayleyModel GZ2 where
  n := 12
  elt := gz2Elt
  mul := gz2Mul
  inv := gz2Inv
  zero_lt := by decide
  elt_zero := rfl
  mul_lt a ha b hb := (gz2_mul_spec a ha b hb).1
  elt_mul a ha b hb := (gz2_mul_spec a ha b hb).2
  inv_lt a ha := (gz2_inv_spec a ha).1
  elt_inv a ha := (gz2_inv_spec a ha).2
  surj := gz2_surj
  inj := gz2_inj

/-- The mask of `U_{i+1}`. -/
def subgroupMask (i : Fin 10) : ℕ :=
  ![1, 3, 5, 9, 1281, 15, 1365, 1449, 3843, 4095] i

theorem decode_subgroupMask : ∀ i, gz2Model.decode (subgroupMask i) = subgroupOf i := by
  decide +kernel

/-- The ten masks are subgroups (contain `1`, closed under products and
inverses). -/
theorem subgroupMask_isSubgroup : ∀ i, gz2Model.IsSubgroupMask (subgroupMask i) := by
  decide +kernel

theorem one_mem_subgroupOf (i : Fin 10) : (1 : GZ2) ∈ subgroupOf i := by
  rw [← decode_subgroupMask]
  exact (subgroupMask_isSubgroup i).one_mem

theorem mul_mem_subgroupOf (i : Fin 10) : ∀ a ∈ subgroupOf i, ∀ b ∈ subgroupOf i, a * b ∈ subgroupOf i := by
  rw [← decode_subgroupMask]
  exact (subgroupMask_isSubgroup i).mul_mem

theorem inv_mem_subgroupOf (i : Fin 10) : ∀ a ∈ subgroupOf i, a⁻¹ ∈ subgroupOf i := by
  rw [← decode_subgroupMask]
  exact (subgroupMask_isSubgroup i).inv_mem

/-- **The subgroups of `S₃ × ℤ/2` up to conjugacy, by generation.** Every
subgroup is a conjugate of some `U_{i+1}`. The conjugates of the ten
representatives (16 subgroups) contain `{1}` and are closed under adjoining
an element, which the kernel checks on the model. -/
theorem exists_conj_subgroupOf (H : Subgroup GZ2) [DecidablePred (· ∈ H)] :
    ∃ i : Fin 10, ∃ g : GZ2, Finset.univ.filter (· ∈ H) = conjFinset g (subgroupOf i) := by
  have h1 : 1 ∈ gz2Model.conjClosure (List.ofFn subgroupMask) := by decide +kernel
  have hgen : ∀ m ∈ gz2Model.conjClosure (List.ofFn subgroupMask), ∀ g < gz2Model.n,
      m.testBit g = false →
        gz2Model.gen 5 m g ∈ gz2Model.conjClosure (List.ofFn subgroupMask) := by
    decide +kernel
  obtain ⟨r, hr, g, hg⟩ := gz2Model.exists_conj_subgroup_of_genClosed _ 5 h1 hgen H
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
  exact ⟨i, g, by rw [hg, decode_subgroupMask]⟩

end ColumnarGSets.Burnside
