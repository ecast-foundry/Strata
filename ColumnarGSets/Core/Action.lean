module

public import ColumnarGSets.Core.Chain
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Action: the `P × K` action on chains

This module defines the action of `P × K` on `Chain A r k`, where:

- `P` acts on the columns (`Fin r`), by permuting Wyckoff sites.
- `K` acts on the rows (`Fin k`) and on the atoms `A`, by flipping the
  layer order and (optionally) the atom signs.

The two actions commute because they modify disjoint coordinates of the
matrix (columns vs. rows+atoms). This is the structural reason why the
symmetry group `G` of the JAM framework is a direct product `S_r × K`,
and not a more complex semidirect product.

## Main definitions

- `MulAction (P × K) (Chain A r k)`: the combined action, defined as
  `g • c = ⟨fun i j => g.2 • c.rows (g.2⁻¹ • i) (g.1⁻¹ • j)⟩`.

## Main results

- `one_smul`, `mul_smul`: the action laws.

## Implementation notes

The action is defined by pre-composition and post-composition:

- `g.1⁻¹ • j` and `g.2⁻¹ • i` pre-compose the permutation and the flip
  (contravariant action).
- `g.2 • _` post-composes the sign flip on the atom (covariant action).

This is the standard convention for group actions on function spaces
(permuting the domain contravariantly, transforming the codomain
covariantly).

The `[MulAction P (Fin r)]`, `[MulAction K (Fin k)]`, and `[MulAction K A]`
instances are required as parameters, so that the action is defined for
any choice of `P`, `K`, `A`, `r`, `k`. The JAM instance (`P = S₃`,
`K = Bool`, `A = Token Unit`, `r = 3`) is in `Instances/JAM/`.

## References

- Paper §3, Definition 3.2 (the action of `G = S_r × K`).
- [ADR-0001](../../docs/adr/0001-use-bool-for-jamk.md): `K = Bool` in the
  JAM instance, not `ZMod 2`.
- [ADR-0002](../../docs/adr/0002-planar-buckled-distinction.md): the
  planar/buckled distinction is a choice of `[MulAction K A]` in the
  JAM instance.
- Related: `Core/Chain.lean`, `Orbits/Equivalence.lean`.
-/

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}
variable {P : Type} [Group P] {K : Type} [Group K]
variable [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]

instance : MulAction (P × K) (Chain A r k) where
  smul g c := ⟨fun i j => g.2 • (c.rows (g.2⁻¹ • i) (g.1⁻¹ • j))⟩
  one_smul c := by
    apply Chain.ext
    funext i j
    show (1 : K) • (c.rows ((1 : K)⁻¹ • i) ((1 : P)⁻¹ • j)) = c.rows i j
    simp
  mul_smul g h c := by
    apply Chain.ext
    funext i j
    show (g.2 * h.2) • (c.rows ((g.2 * h.2)⁻¹ • i) ((g.1 * h.1)⁻¹ • j))
       = g.2 • (h.2 • (c.rows (h.2⁻¹ • (g.2⁻¹ • i)) (h.1⁻¹ • (g.1⁻¹ • j))))
    rw [mul_inv_rev, mul_inv_rev]
    simp only [mul_smul]

end ColumnarGSets.Core
