module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Chain: the primary data type of the formalization

This module defines `Chain A r k`, the fundamental data structure of the
Columnar G-Sets framework: a `k × r` matrix of atoms from `A`.

A `Chain` represents a stacking of `k` layers, each layer being a row of
`r` atomic sites (the Wyckoff positions of the material). The two indices
of the matrix — layers (rows) and Wyckoff sites (columns) — are
independent, which is precisely why the symmetry group `G` of the
framework is a direct product `S_r × K`: one factor acts on the columns,
the other on the rows and on the atoms themselves.

## Main definitions

- `Chain A r k`: a `k × r` matrix over `A`, stored as `Fin k → Fin r → A`.
- `Row A r`: a single row of `r` atoms, defined as `Fin r → A`.
- `Column A k`: a single column of `k` atoms, defined as `Fin k → A`.

## Main results

- `Chain.ext`: two chains are equal if their `rows` are equal.
- `Chain.instFintype`: `Chain A r k` is finite whenever `A` is.
- `Chain.instCoeFun`: a chain coerces to `Fin k → Fin r → A`, so `c i j`
  is the atom at layer `i` and site `j`.

## Implementation notes

`Chain` is a `structure` rather than a plain `abbrev` for
`Fin k → Fin r → A`. The reason is ergonomic: `structure` generates
`Chain.ext`, `Chain.mk`, `.rows`, and the `CoeFun` instance, which are
used throughout the codebase. An `abbrev` would lose these, forcing
explicit `funext` and eliminating `Chain.ext`.

## References

- Paper §3, Definition 3.1 (the `k × r` array of layer descriptors).
- [ADR-0002](../../docs/adr/0002-planar-buckled-distinction.md): the
  planar/buckled distinction is handled in `Instances/JAM/`, not here;
  `Chain A r k` is `OptionType`-free.
- Related: `Core/Action.lean` (the group action on `Chain`),
  `Orbits/Columns.lean` (columns and multisets).
-/

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}

/-- A `k × r` matrix of atoms from `A`.

  A `Chain` represents a stacking of `k` layers, each layer being a row
  of `r` atomic sites (the Wyckoff positions of the material). The two
  indices — layers (`Fin k`) and Wyckoff sites (`Fin r`) — are
  independent, which is why the symmetry group `G = S_r × K` of the
  framework is a direct product: one factor acts on the columns, the
  other on the rows and on the atoms.

  See `docs/adr/0002-planar-buckled-distinction.md` for the rationale
  behind the absence of an `OptionType` index (handled in
  `Instances/JAM/`, not here). -/
structure Chain (A : Type) (r k : ℕ) : Type where
  rows : Fin k → Fin r → A

instance [Fintype A] : Fintype (Chain A r k) :=
  Fintype.ofEquiv
    (Fin k → Fin r → A)
    { toFun := fun f => ⟨f⟩
      invFun := fun c => c.rows
      left_inv := by intro _; rfl
      right_inv := by intro c; cases c; rfl }

/-- A single row of `r` atoms, i.e., a layer of the stacking. -/
abbrev Row (A : Type) (r : ℕ) : Type := Fin r → A

/-- A single column of `k` atoms, i.e., a Wyckoff site across all layers. -/
abbrev Column (A : Type) (k : ℕ) : Type := Fin k → A

/-- Two chains are equal if their `rows` functions are equal.

  This is the `[ext]` lemma for `Chain`. It is registered as an
  extensionality lemma, so `ext i j` works on chain equalities. -/
@[ext] lemma Chain.ext {c₁ c₂ : Chain A r k}
    (h : c₁.rows = c₂.rows) : c₁ = c₂ := by
  cases c₁; cases c₂
  exact congrArg Chain.mk h

instance : CoeFun (Chain A r k) (fun _ => Fin k → Fin r → A) :=
  ⟨Chain.rows⟩

end ColumnarGSets.Core
