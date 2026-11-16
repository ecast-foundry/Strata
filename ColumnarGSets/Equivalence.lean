module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import ColumnarGSets.GroupAction

/-!
# Equivalence: legacy `JamEquiv` and the equivalence relation on chains

**Legacy status**: This module defines `JamEquiv`, the orbit equivalence
relation for the JAM group. It is superseded by `Orbits/Equivalence.lean`
(the general `OrbitEquiv`) and its JAM instantiation. Kept because
`ListPermEquiv.lean`, `ColumnMultisets.lean`, and `KappaOptimal.lean`
depend on it. Migration pending
([ADR-0012](../../docs/adr/0012-legacy-migration-pending.md)).

## Main definitions

- `JamEquiv o a b : Prop`: `∃ g : G, g • a = b`.

## Main results

- `jamEquiv_refl`, `jamEquiv_symm`, `jamEquiv_trans`: the three
  equivalence properties.
- `jamEquiv_equivalence`: the three properties packaged as an
  `Equivalence`.

## Implementation notes

**`JamEquiv` is the JAM-specific version** of `OrbitEquiv`. The general
`OrbitEquiv` (in `Orbits/Equivalence.lean`) is parametric in `P` and `K`.
`JamEquiv` fixes `P = Equiv.Perm (Fin 3)` and `K = Multiplicative (ZMod 2)`,
which is what the paper uses abstractly. The concrete computational side
(`Burnside/`) uses `Bool` for `K`; see
[ADR-0001](../../docs/adr/0001-use-bool-for-jamk.md).

**The three equivalence properties** are proved by direct group-theoretic
arguments: reflexivity from `1 • a = a`, symmetry from `g⁻¹ • (g • a) = a`,
and transitivity from `(h * g) • a = h • (g • a)`.

## References

- Paper §4, Definition 4.1 (`def:equiv`).
- Paper §4, Lemma 4.2 (`lem:equiv`, equivalence relation).
- [ADR-0001](../../docs/adr/0001-use-bool-for-jamk.md): `K = Bool` in
  the concrete instance.
- [ADR-0012](../../docs/adr/0012-legacy-migration-pending.md): migration
  plan.
- Related: `Orbits/Equivalence.lean` (general), `GroupAction.lean` (the
  action used here).
-/

@[expose] public section

namespace ColumnarGSets

variable {Atom : Type} {k : ℕ}

def JamEquiv (o : OptionType) (a b : Chain o Atom k) : Prop :=
  ∃ g : G, g • a = b

lemma jamEquiv_refl (o : OptionType) (a : Chain o Atom k) : JamEquiv o a a :=
  ⟨1, one_smul G a⟩

lemma jamEquiv_symm (o : OptionType) {a b : Chain o Atom k}
    (h : JamEquiv o a b) : JamEquiv o b a := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, by rw [← hg, smul_smul, inv_mul_cancel, one_smul]⟩

lemma jamEquiv_trans (o : OptionType) {a b c : Chain o Atom k}
    (hab : JamEquiv o a b) (hbc : JamEquiv o b c) : JamEquiv o a c := by
  obtain ⟨g₁, h₁⟩ := hab
  obtain ⟨g₂, h₂⟩ := hbc
  exact ⟨g₂ * g₁, by rw [← smul_smul, h₁, h₂]⟩

theorem jamEquiv_equivalence (o : OptionType) :
    Equivalence (JamEquiv (Atom := Atom) (k := k) o) :=
  ⟨jamEquiv_refl o, jamEquiv_symm o, jamEquiv_trans o⟩

end ColumnarGSets
