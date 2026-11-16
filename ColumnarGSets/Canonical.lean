module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
public import ColumnarGSets.Basic
public import ColumnarGSets.GroupAction
public import ColumnarGSets.Equivalence

/-!
# Canonical: legacy canonical representative `κ` and its uniqueness

**Legacy status**: This module defines `κ` (via `Finset.min'`) and proves
Theorem 3.9 (uniqueness). It is superseded by `Canonical/Computable.lean`
(the computable version `κComputable`) and by the general structural results
in `Canonical.lean` (pending). Kept because `ListPermEquiv.lean` and
`ColumnMultisets.lean` depend on it. Migration pending
([ADR-0012](../../docs/adr/0012-legacy-migration-pending.md)).

## Main definitions

- `orbitFinset`, `self_mem_orbitFinset`, `orbitFinset_nonempty`: the
  orbit as a `Finset`.
- `κ (a) := Finset.min' (orbitFinset a) _`: the canonical representative
  (minimum of the orbit under `s`).
- `LinearOrder (Token Atom)`, `LinearOrder (Row Atom)`,
  `LinearOrder (Chain o Atom k)`: the lexicographic order `s`, defined
  via `LinearOrder.lift' Fintype.equivFin` (noncomputable).

## Main results

- `κ_mem_orbit`, `κ_le_of_mem`: `κ a` is in the orbit and is the minimum.
- `orbitFinset_eq_of_jamEquiv`: equivalent chains have equal orbits.
- `orbitFinset_eq_of_common_mem`: overlapping orbits are equal.
- `κ_eq_iff`: **Theorem 3.9** (uniqueness of `κ`).

## Implementation notes

**The `LinearOrder` instances here are `noncomputable`** (they use
`LinearOrder.lift' Fintype.equivFin`, which depends on
`Classical.choice`). This is why `Canonical/Computable.lean` provides
`κComputable`, which is computable and used for `native_decide` (see
[ADR-0004](../../docs/adr/0004-kappa-computable.md)).

**The order `s`** here is `LinearOrder.lift' Fintype.equivFin`, not the
explicit `chainLexLe` of `Core/Order.lean`. The two orders are
*conceptually* the same (lexicographic) but not *definitionally* the same.
The migration (ADR-0012) will replace the `noncomputable` `LinearOrder`
with `chainLexLe` and align the two `κ` definitions.

**Theorem 3.9** (`κ_eq_iff`) is the core of the paper: two chains are
equivalent iff they have the same canonical representative. The proof
uses the orbit properties and `le_antisymm`.

## References

- Paper §4, Definition 4.7 (`def:kappa`).
- Paper §4, Theorem 3.9 (`thm:uniqueness`).
- [ADR-0003](../../docs/adr/0003-chain-lexicographic-order.md): the order
  `s` used by `κ`.
- [ADR-0004](../../docs/adr/0004-kappa-computable.md): `κComputable`.
- [ADR-0012](../../docs/adr/0012-legacy-migration-pending.md): migration
  plan.
- Related: `Canonical/Computable.lean` (computable version),
  `KappaOptimal.lean` (structural decomposition of `κ`).
-/

@[expose] public section

namespace ColumnarGSets

variable {Atom : Type} {k : ℕ} {o : OptionType}

noncomputable instance [Fintype Atom] [LinearOrder Atom] : LinearOrder (Token Atom) :=
  LinearOrder.lift' (Fintype.equivFin (Token Atom)) (Fintype.equivFin (Token Atom)).injective

noncomputable instance [Fintype Atom] [LinearOrder Atom] : LinearOrder (Row Atom) :=
  LinearOrder.lift' (Fintype.equivFin (Row Atom)) (Fintype.equivFin (Row Atom)).injective

noncomputable instance [Fintype Atom] [LinearOrder Atom] : LinearOrder (Chain o Atom k) :=
  LinearOrder.lift' (Fintype.equivFin (Chain o Atom k)) (Fintype.equivFin (Chain o Atom k)).injective

noncomputable def orbitFinset (a : Chain o Atom k) : Finset (Chain o Atom k) := by
  classical
  exact (Finset.univ : Finset G).image (fun g => g • a)

lemma mem_orbitFinset_iff {a b : Chain o Atom k} :
    b ∈ orbitFinset a ↔ ∃ g : G, g • a = b := by
  classical
  simp [orbitFinset, Finset.mem_image]

lemma self_mem_orbitFinset (a : Chain o Atom k) : a ∈ orbitFinset a := by
  rw [mem_orbitFinset_iff]
  exact ⟨1, by simp⟩

lemma orbitFinset_nonempty (a : Chain o Atom k) : (orbitFinset a).Nonempty :=
  ⟨a, self_mem_orbitFinset a⟩

lemma orbitFinset_eq_of_jamEquiv {a b : Chain o Atom k}
    (h : JamEquiv o a b) : orbitFinset a = orbitFinset b := by
  classical
  obtain ⟨g, hg⟩ := h
  ext x
  rw [mem_orbitFinset_iff, mem_orbitFinset_iff]
  constructor
  · rintro ⟨h', hh'⟩
    refine ⟨h' * g⁻¹, ?_⟩
    rw [← hg, smul_smul]
    simp [hh']
  · rintro ⟨h', hh'⟩
    refine ⟨h' * g, ?_⟩
    rw [← hh', ← hg, smul_smul]

lemma orbitFinset_eq_of_common_mem {a b x : Chain o Atom k}
    (hxa : x ∈ orbitFinset a) (hxb : x ∈ orbitFinset b) :
    orbitFinset a = orbitFinset b := by
  rw [mem_orbitFinset_iff] at hxa hxb
  obtain ⟨g₁, hg₁⟩ := hxa
  obtain ⟨g₂, hg₂⟩ := hxb
  apply orbitFinset_eq_of_jamEquiv
  refine ⟨g₂⁻¹ * g₁, ?_⟩
  rw [← smul_smul, hg₁, ← hg₂, smul_smul]
  simp

variable [Fintype Atom] [LinearOrder Atom]

noncomputable def κ (a : Chain o Atom k) : Chain o Atom k :=
  Finset.min' (orbitFinset a) (orbitFinset_nonempty a)

lemma κ_mem_orbit (a : Chain o Atom k) : κ a ∈ orbitFinset a :=
  Finset.min'_mem _ _

lemma κ_le_of_mem {a b : Chain o Atom k} (hb : b ∈ orbitFinset a) : κ a ≤ b :=
  Finset.min'_le _ _ hb

/-- **Theorem 3.9** (`thm:uniqueness` of the paper): two chains have the
same canonical representative `κ` if and only if they are `JamEquiv`.

Forward direction: if `κ a = κ b`, then `κ a` lies in both orbits, so the
orbits coincide (`orbitFinset_eq_of_common_mem`), hence `a` and `b` are
`JamEquiv`.

Backward direction: if `a ∼ b`, then the orbits are equal, so their
minima under `s` coincide; `le_antisymm` on the two `κ_le_of_mem` bounds
gives `κ a = κ b`. -/
theorem κ_eq_iff (a b : Chain o Atom k) :
    κ a = κ b ↔ JamEquiv o a b := by
  constructor
  · intro h
    have ha : κ a ∈ orbitFinset a := κ_mem_orbit a
    have hb : κ b ∈ orbitFinset b := κ_mem_orbit b
    have ha' : κ b ∈ orbitFinset a := h ▸ ha
    have heq : orbitFinset a = orbitFinset b := orbitFinset_eq_of_common_mem ha' hb
    have ha_mem : a ∈ orbitFinset a := self_mem_orbitFinset a
    rw [heq] at ha_mem
    rw [mem_orbitFinset_iff] at ha_mem
    obtain ⟨g, hg⟩ := ha_mem
    exact ⟨g⁻¹, by rw [← hg]; simp⟩
  · intro h
    have heq : orbitFinset a = orbitFinset b := orbitFinset_eq_of_jamEquiv h
    have h1 : κ a ≤ κ b := κ_le_of_mem (heq.symm ▸ κ_mem_orbit b)
    have h2 : κ b ≤ κ a := κ_le_of_mem (heq ▸ κ_mem_orbit a)
    exact le_antisymm h1 h2

end ColumnarGSets
