module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Chain: the primary data type of the formalization

This module defines `Chain A r n`, the fundamental data structure of the
Columnar G-Sets framework: a `n × r` matrix of tokens from `A`.

A `Chain` represents a stacking of `n` layers, each layer being a row of
`r` atomic sites (the Wyckoff positions of the material). The two indices
of the matrix — layers (rows) and Wyckoff sites (columns) — are
independent, which is precisely why the symmetry group `G` of the
framework is a direct product `S_r × K`: one factor acts on the columns,
the other on the rows and on the tokens themselves.

## Main definitions

- `Chain A r n`: a `n × r` matrix over `A`, stored as `Fin n → Fin r → A`.
- `Row A r`: a single row of `r` tokens, defined as `Fin r → A`.
- `Column A n`: a single column of `n` tokens, defined as `Fin n → A`.

## Main results

- `Chain.ext`: two chains are equal if their `rows` are equal.
- `Chain.instFintype`: `Chain A r n` is finite whenever `A` is.
- `Chain.instCoeFun`: a chain coerces to `Fin n → Fin r → A`, so `c i j`
  is the token at layer `i` and site `j`.

## Implementation notes

`Chain` is a `structure` rather than a plain `abbrev` for
`Fin n → Fin r → A`. The reason is ergonomic: `structure` generates
`Chain.ext`, `Chain.mk`, `.rows`, and the `CoeFun` instance, which are
used throughout the codebase. An `abbrev` would lose these, forcing
explicit `funext` and eliminating `Chain.ext`.

## References

- [ADR-0002](../../docs/adr/0002-planar-buckled-distinction.md): the
  planar/buckled distinction is handled in `Instances/JAM/`, not here;
  `Chain A r n` is `OptionType`-free.
- Related: `Framework/Spec.lean` (the group action on chains),
  `Framework/Columns.lean` (columns and multisets).
-/

@[expose] public section

namespace Strata.Core

variable {A : Type} {r n : ℕ}

/-- A `n × r` matrix of tokens from `A`.

  A `Chain` represents a stacking of `n` layers, each layer being a row
  of `r` atomic sites (the Wyckoff positions of the material). The two
  indices — layers (`Fin n`) and Wyckoff sites (`Fin r`) — are
  independent, which is why the symmetry group `G = S_r × K` of the
  framework is a direct product: one factor acts on the columns, the
  other on the rows and on the tokens.

  See `docs/adr/0002-planar-buckled-distinction.md` for the rationale
  behind the absence of an `OptionType` index (handled in
  `Instances/JAM/`, not here). -/
structure Chain (A : Type) (r n : ℕ) : Type where
  rows : Fin n → Fin r → A

instance [Fintype A] : Fintype (Chain A r n) :=
  Fintype.ofEquiv
    (Fin n → Fin r → A)
    { toFun := fun f => ⟨f⟩
      invFun := fun c => c.rows
      left_inv := by intro _; rfl
      right_inv := by intro c; cases c; rfl }

/-- A single row of `r` tokens, i.e., a layer of the stacking. -/
abbrev Row (A : Type) (r : ℕ) : Type := Fin r → A

/-- A single column of `n` tokens, i.e., a Wyckoff site across all layers. -/
abbrev Column (A : Type) (n : ℕ) : Type := Fin n → A

/-- Two chains are equal if their `rows` functions are equal.

  This is the `[ext]` lemma for `Chain`. It is registered as an
  extensionality lemma, so `ext i j` works on chain equalities. -/
@[ext] lemma Chain.ext {c₁ c₂ : Chain A r n}
    (h : c₁.rows = c₂.rows) : c₁ = c₂ := by
  cases c₁; cases c₂
  exact congrArg Chain.mk h

instance : CoeFun (Chain A r n) (fun _ => Fin n → Fin r → A) :=
  ⟨Chain.rows⟩

end Strata.Core
