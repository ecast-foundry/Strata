module

public import Strata.Core.Chain
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Action: the `P × K` action on chains

This module defines the action of `P × K` on `Chain A r n`, where:

- `P` acts on the columns (`Fin r`), by permuting Wyckoff sites.
- `K` acts on the rows (`Fin n`) and on the tokens `A`, by flipping the
  layer order and (optionally) the token signs.

The two actions commute because they modify disjoint coordinates of the
matrix (columns vs. rows+tokens). This is the structural reason why the
symmetry group `G` of the JAM framework is a direct product `S_r × K`,
and not a more complex semidirect product.

## Main definitions

- `MulAction (P × K) (Chain A r n)`: the combined action, defined as
  `g • c = ⟨fun i j => g.2 • c.rows (g.2⁻¹ • i) (g.1⁻¹ • j)⟩`.

## Main results

- `one_smul`, `mul_smul`: the action laws.

## Implementation notes

The action is defined by pre-composition and post-composition:

- `g.1⁻¹ • j` and `g.2⁻¹ • i` pre-compose the permutation and the flip
  (contravariant action).
- `g.2 • _` post-composes the sign flip on the token (covariant action).

This is the standard convention for group actions on function spaces
(permuting the domain contravariantly, transforming the codomain
covariantly).

The `[MulAction P (Fin r)]`, `[MulAction K (Fin n)]`, and `[MulAction K A]`
instances are required as parameters, so that the action is defined for
any choice of `P`, `K`, `A`, `r`, `n`. The JAM instance (`P = S₃`,
`K = Bool`, `A = Token Unit`, `r = 3`) is in `Instances/JAM/`.

## References

- [ADR-0001](../../docs/adr/0001-use-bool-for-jamk.md): `K = Bool` in the
  JAM instance, not `ZMod 2`.
- [ADR-0002](../../docs/adr/0002-planar-buckled-distinction.md): the
  planar/buckled distinction is a choice of `[MulAction K A]` in the
  JAM instance.
- Related: `Core/Chain.lean`, `Orbits/Equivalence.lean`.
-/

@[expose] public section

namespace Strata.Core

variable {A : Type} {r n : ℕ}
variable {P : Type} [Group P] {K : Type} [Group K]
variable [MulAction P (Fin r)] [MulAction K (Fin n)] [MulAction K A]

/-- The combined action of `P × K` on `Chain A r n`.

  The two factors act on disjoint coordinates:

  - `P` acts on the columns (`Fin r`), by permuting Wyckoff sites
    (contravariantly, via `g.1⁻¹ • j`).
  - `K` acts on the rows (`Fin n`, via `g.2⁻¹ • i`) and on the tokens
    `A` (covariantly, via `g.2 • _`).

  Because the two factors modify disjoint coordinates, the actions
  commute, and `P × K` acts on `Chain A r n` as a direct product.

  This is the general form of the JAM action: for JAM, `P = S₃` acts
  on the 3 Wyckoff positions, and `K = Bool` flips the layer order and
  (for buckled options) sign-flips the tokens. See
  `Instances/JAM/Instances.lean` for the concrete instance. -/
instance : MulAction (P × K) (Chain A r n) where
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

end Strata.Core
