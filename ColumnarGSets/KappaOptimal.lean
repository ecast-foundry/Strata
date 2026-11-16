module

public import ColumnarGSets.Canonical
public import ColumnarGSets.ColumnMultisets
public import Mathlib.Data.Finset.Card

/-!
# KappaOptimal: legacy structural decomposition of `κ` (Theorem 3.11)

**Legacy status**: This module proves the structural part of the paper's
Theorem 3.11 (`thm:kappa_optimal`): `κ(a) = min (κS3 a) (κS3 (v · a))`.
It is the legacy version; migration to `Canonical/Optimal.lean` is
pending ([ADR-0012](../../docs/adr/0012-legacy-migration-pending.md)).

## Main definitions

- `orbitS3 b`: the `S₃`-orbit of `b` as a `Finset`.
- `κS3 b`: the minimum of the `S₃`-orbit of `b` (under `s`).

## Main results

- `mem_orbitS3_iff`, `orbitS3_nonempty`: properties of `orbitS3`.
- `κS3_mem_orbitS3`, `κS3_le_of_mem`, `κS3_achievable`: properties of
  `κS3`.
- `orbitFinset_eq_union`: `orbitFinset a = orbitS3 a ∪ orbitS3 (v · a)`
  (the orbit under `G` decomposes as the union of the two `S₃`-orbits).
- `κ_eq_min_κS3`: **Theorem 3.11 (structural part)**, the main result.

## Implementation notes

**The structural decomposition** is the key insight of Theorem 3.11: the
orbit under `G` is the union of the two `S₃`-orbits (of `a` and `v · a`),
so `κ(a)` is the minimum of the two `S₃`-minima. This is what gives the
"constant 2" in the optimal computation: only 2 `S₃`-minima, not 12
group elements.

**The computable version** of this decomposition (using `chainLexLe` and
the `Bool`-based group) is in `Canonical/Computable.lean`. This module
uses the legacy `LinearOrder` (noncomputable) and the legacy `G`
(`Multiplicative (ZMod 2)`).

## References

- Paper §4, Theorem 3.11 (`thm:kappa_optimal`).
- Paper §4, Remark 4.12 (`rem:optimality`, the constant 2).
- [ADR-0003](../../docs/adr/0003-chain-lexicographic-order.md): the
  order used by `κS3`.
- [ADR-0004](../../docs/adr/0004-kappa-computable.md): the computable
  version.
- [ADR-0012](../../docs/adr/0012-legacy-migration-pending.md): migration
  plan.
- Related: `Canonical.lean` (the literal `κ`),
  `ColumnMultisets.lean` (`jamEquiv_iff_orbit_union` is here).
-/

@[expose] public section

namespace ColumnarGSets

variable {Atom : Type} {k : ℕ} {o : OptionType}

noncomputable def orbitS3 (b : Chain o Atom k) : Finset (Chain o Atom k) := by
  classical
  exact (Finset.univ : Finset (Equiv.Perm (Fin 3))).image (fun π => π • b)

lemma mem_orbitS3_iff {b x : Chain o Atom k} :
    x ∈ orbitS3 b ↔ ∃ π : Equiv.Perm (Fin 3), π • b = x := by
  classical
  rw [orbitS3]
  simp [Finset.mem_image, eq_comm]

lemma orbitS3_nonempty (b : Chain o Atom k) : (orbitS3 b).Nonempty := by
  classical
  exact ⟨b, mem_orbitS3_iff.mpr ⟨1, one_smul _ _⟩⟩

lemma orbitFinset_eq_union [DecidableEq Atom] (a : Chain o Atom k) :
    orbitFinset a = orbitS3 a ∪ orbitS3 (v • a) := by
  classical
  ext x
  rw [Finset.mem_union, mem_orbitS3_iff, mem_orbitS3_iff, mem_orbitFinset_iff]
  exact jamEquiv_iff_orbit_union a x

variable [Fintype Atom] [LinearOrder Atom]

noncomputable def κS3 (b : Chain o Atom k) : Chain o Atom k :=
  Finset.min' (orbitS3 b) (orbitS3_nonempty b)

lemma κS3_mem_orbitS3 (b : Chain o Atom k) : κS3 b ∈ orbitS3 b :=
  Finset.min'_mem _ _

lemma κS3_le_of_mem {b x : Chain o Atom k} (h : x ∈ orbitS3 b) : κS3 b ≤ x :=
  Finset.min'_le _ _ h

/-- **Theorem 3.11** (`thm:kappa_optimal` of the paper), structural part:
the canonical representative `κ a` is the minimum of the two `S₃`-minima,
one over `Orb_{S₃}(a)` and one over `Orb_{S₃}(v · a)`.

This is the "constant 2" of the paper's Remark 4.12: the `G`-orbit of `a`
decomposes as the union of the two `S₃`-orbits (`orbitFinset_eq_union`),
so `κ` is computable in `2` `S₃`-minimizations instead of `|G| = 12`
group evaluations.

The algebraic identity is `orbitFinset a = orbitS3 a ∪ orbitS3 (v · a)`,
combined with `Finset.min'_le` and `min` bounds on both sides. -/
theorem κ_eq_min_κS3 (a : Chain o Atom k) :
    κ a = min (κS3 a) (κS3 (v • a)) := by
  classical
  have heq : orbitFinset a = orbitS3 a ∪ orbitS3 (v • a) := orbitFinset_eq_union a
  apply le_antisymm
  · apply le_min
    · apply Finset.min'_le
      rw [heq]
      exact Finset.mem_union_left _ (Finset.min'_mem _ _)
    · apply Finset.min'_le
      rw [heq]
      exact Finset.mem_union_right _ (Finset.min'_mem _ _)
  · have hκ : κ a ∈ orbitS3 a ∪ orbitS3 (v • a) := by
      rw [← heq]
      exact κ_mem_orbit a
    rw [Finset.mem_union] at hκ
    rcases hκ with h | h
    · calc min (κS3 a) (κS3 (v • a))
          ≤ κS3 a := min_le_left _ _
        _ ≤ κ a := Finset.min'_le _ _ h
    · calc min (κS3 a) (κS3 (v • a))
          ≤ κS3 (v • a) := min_le_right _ _
        _ ≤ κ a := Finset.min'_le _ _ h

end ColumnarGSets
