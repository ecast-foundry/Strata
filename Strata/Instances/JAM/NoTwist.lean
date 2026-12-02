module

public import Strata.Instances.JAM.Dichotomy

/-!
# BPL and BU: equal counts with no isomorphism of groups behind them

Some options with equal counts for every `n` are isomorphic up to an
isomorphism of their groups that carries one stabilizer onto the other
(`ColumnarSpec.card_orbits_twist`: polar and antipolar layers of the
PbO-type cell, adjacent-planar and diagonal-buckled options of the square
cell). BPL and BU, which have the same counts for every `n ≥ 2`
(`card_orbits_BPL_eq_BU`), are not of that kind: **no isomorphism of
groups** `S₃ × ℤ/2 ≃* S₃ × ℤ/2` carries the stabilizer of a BPL row onto
that of a BU row (`no_twist_BPL_BU`), whether or not it keeps the action
on the layers.

The reason is the center. The center of `S₃ × ℤ/2` is `{1, v}`, so every
automorphism fixes `v`; and `v` fixes every BPL row but no BU row.

So equal counts arise in (at least) three ways:

1. an isomorphism of groups matching the stabilizers (polar/antipolar,
   adjP/diagB): a bijection for every `n`;
2. BPL/BU: isomorphic `G`-sets for even `n` (the BPL/BU Dichotomy), and
   for odd `n` an equality of Burnside sums with no bijection behind it,
   not even a twisted one;
3. the FeSe shift by one layer (`Instances/PbO/Substrate.lean`): an
   equality of Burnside sums between different numbers of layers.

## Main results

- `center_GJ`: the center of `S₃ × ℤ/2` is `{1, v}`.
- **`no_twist_BPL_BU`**: no isomorphism of groups matches the stabilizers.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.JAM

open Strata.Framework

/-- The center of `S₃ × ℤ/2` is `{1, v}`. -/
lemma center_GJ : ∀ z : Gs (Fin 2) .buckled, (∀ x, z * x = x * z) → z = 1 ∨ z = vB := by
  decide

lemma vP_central : ∀ y : Gs (Fin 2) .planar, vP * y = y * vP := by decide

lemma vP_fixes : vP • baseBPL = baseBPL := by decide +kernel

lemma vB_moves : vB • baseBU ≠ baseBU := by decide +kernel

/-- **No isomorphism of groups behind the equal counts of BPL and BU**: none
carries the stabilizer of a BPL row onto that of a BU row. -/
theorem no_twist_BPL_BU :
    ¬ ∃ α : Gs (Fin 2) .planar ≃* Gs (Fin 2) .buckled,
      ∀ g, g • baseBPL = baseBPL ↔ α g • baseBU = baseBU := by
  rintro ⟨α, hα⟩
  have hc : ∀ x, α vP * x = x * α vP := fun x => by
    obtain ⟨y, rfl⟩ := α.surjective x
    rw [← map_mul, ← map_mul, vP_central]
  have hne : α vP ≠ 1 := fun h => by
    have := α.injective (h.trans (map_one α).symm)
    exact absurd (congrArg Prod.snd this) (by decide)
  have hv : α vP = vB := (center_GJ _ hc).resolve_left hne
  exact vB_moves (hv ▸ (hα vP).1 vP_fixes)

end Strata.Instances.JAM
