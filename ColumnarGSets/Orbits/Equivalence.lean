module

public import ColumnarGSets.Core.Action
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Equivalence: the orbit equivalence relation on chains

This module defines `OrbitEquiv`, the equivalence relation on `Chain A r k`
induced by the action of `P × K`. Two chains are equivalent iff they lie
in the same orbit under the symmetry group.

The relation is **parametric in `P` and `K`**: it works for any group
acting on `Fin r` and on `Fin k × A`. The JAM instance (`P = S₃`,
`K = Bool`, `A = Token Unit`, `r = 3`) is in `Instances/JAM/`.

## Main definitions

- `OrbitEquiv P K (a b : Chain A r k) : Prop`: the relation
  `∃ g : P × K, g • a = b`.

## Main results

- `orbitEquiv_refl`: `OrbitEquiv` is reflexive (`g = 1`).
- `orbitEquiv_symm`: `OrbitEquiv` is symmetric (`g = h⁻¹`).
- `orbitEquiv_trans`: `OrbitEquiv` is transitive (`g = h₂ * h₁`).
- `orbitEquiv_equivalence`: the three properties together, packaged as an
  `Equivalence` instance.

## Implementation notes

The type parameters `P` and `K` are **explicit** in `OrbitEquiv`, not
implicit. This is a deliberate choice: `P` and `K` do not appear in the
types of `a` and `b`, so Lean cannot infer them from the arguments. Making
them explicit forces the caller to specify them, which is the correct
behavior (there is no canonical choice of `P` and `K` for a given chain).

This explicit-parameter pattern is the same as in Mathlib's
`MulAction.orbitRel` and `AddAction.orbitRel`.

The lemma `orbitEquiv_equivalence` packages the three properties as a
single `Equivalence` instance, which allows the use of `Setoid` machinery
(e.g., `Quotient`, `Quotient.lift`, `Quotient.sound`, `Quotient.exact`)
when working with orbits.

## References

- Paper §4, Definition 4.1 (the equivalence relation `~`).
- Paper §4, Lemma 4.2 (the relation is an equivalence).
- [ADR-0001](../../docs/adr/0001-use-bool-for-jamk.md): `K = Bool` in the
  JAM instance.
- [ADR-0002](../../docs/adr/0002-planar-buckled-distinction.md): the
  planar/buckled distinction is a choice of `[MulAction K A]`.
- Related: `Core/Action.lean`, `Canonical/Computable.lean`.
-/

@[expose] public section

namespace ColumnarGSets.Core

variable {A : Type} {r k : ℕ}

def OrbitEquiv (P : Type) [Group P] (K : Type) [Group K]
    [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
    (a b : Chain A r k) : Prop :=
  ∃ g : P × K, g • a = b

lemma orbitEquiv_refl (P : Type) [Group P] (K : Type) [Group K]
    [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
    (a : Chain A r k) : OrbitEquiv P K a a :=
  ⟨1, one_smul _ _⟩

lemma orbitEquiv_symm (P : Type) [Group P] (K : Type) [Group K]
    [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
    {a b : Chain A r k} (h : OrbitEquiv P K a b) : OrbitEquiv P K b a := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, by rw [← hg, smul_smul, inv_mul_cancel, one_smul]⟩

lemma orbitEquiv_trans (P : Type) [Group P] (K : Type) [Group K]
    [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A]
    {a b c : Chain A r k} (hab : OrbitEquiv P K a b) (hbc : OrbitEquiv P K b c) :
    OrbitEquiv P K a c := by
  obtain ⟨g₁, h₁⟩ := hab
  obtain ⟨g₂, h₂⟩ := hbc
  exact ⟨g₂ * g₁, by rw [← smul_smul, h₁, h₂]⟩

theorem orbitEquiv_equivalence (P : Type) [Group P] (K : Type) [Group K]
    [MulAction P (Fin r)] [MulAction K (Fin k)] [MulAction K A] :
    Equivalence (OrbitEquiv (A := A) (r := r) (k := k) P K) :=
  ⟨orbitEquiv_refl P K, orbitEquiv_symm P K, orbitEquiv_trans P K⟩

end ColumnarGSets.Core
