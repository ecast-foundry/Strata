module

public import Strata.Instances.PbO.Lateral
public import Strata.Framework.Twist

/-!
# Polar and antipolar layers: isomorphic up to exchanging `m_z` and `ī`

The polar and antipolar FeSe-type layers (`Lateral.lean`) have the same
number of stacks for every number of layers, although no symmetry of the
scaffold relates them. This file says why.

- They are **not isomorphic `G`-sets** (`not_equiv_polar_antipolar`):
  their stabilizers (order 4) are not conjugate. Nor are their fixed-row
  counts equal element by element (they differ at two elements), so the
  equality of counts is not that of a Gassmann pair.
- They are **isomorphic up to an automorphism of `G`**: `swapMzInv`
  multiplies every element that turns the stack over by the central `C₂z`
  and fixes the others. It exchanges the mirror `m_z` and the inversion
  `ī = m_z · C₂z`, keeps the action on the sites and on the layers, and
  carries the stabilizer of the polar row onto that of the antipolar row
  (`stab_swapMzInv`). By `ColumnarSpec.card_orbits_twist`, the counts agree
  for every `n` (`orbits_antipolar_eq'`), now without Burnside sums.

## Main definitions

- `swapMzInv`: the automorphism of the scaffold group.

## Main results

- `not_equiv_polar_antipolar`: not isomorphic `G`-sets.
- `stab_swapMzInv`: the automorphism carries one stabilizer onto the other.
- **`orbits_antipolar_eq'`**: the same counts, by the twisted bijection.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.PbO

open Strata.Framework

/-- `g`, or `g · C₂z` if `g` turns the stack over. -/
def swapFun (g : G) : G := if eps g = 1 then g else g * c2z

lemma swapFun_swapFun : ∀ g, swapFun (swapFun g) = g := by decide

lemma swapFun_mul : ∀ g h, swapFun (g * h) = swapFun g * swapFun h := by decide +kernel

/-- **The automorphism exchanging `m_z` and the inversion**: every element
that turns the stack over is multiplied by the central `C₂z`. -/
def swapMzInv : (lSpec (Fin 3)).G ≃* (lSpec (Fin 3)).G where
  toFun := swapFun
  invFun := swapFun
  left_inv := swapFun_swapFun
  right_inv := swapFun_swapFun
  map_mul' := swapFun_mul

lemma eps_swapFun : ∀ g : G, eps (swapFun g) = eps g := by decide

lemma siteAct_swapFun : ∀ g : G, siteAct (swapFun g) = siteAct g := by decide +kernel

/-- The automorphism carries the stabilizer of the polar row onto that of
the antipolar row. -/
theorem stab_swapMzInv : ∀ g : (lSpec (Fin 3)).G,
    g • polarRow = polarRow ↔ swapMzInv g • antipolarRow = antipolarRow := by
  decide +kernel

/-- No row of the polar orbit has the stabilizer of the antipolar row. -/
lemma stab_ne : ∀ x : (lSpec (Fin 3)).G, ∃ g : (lSpec (Fin 3)).G,
    ¬ (g • x • polarRow = x • polarRow ↔ g • antipolarRow = antipolarRow) := by
  decide +kernel

/-- **Not isomorphic `G`-sets**: no bijection between polar and antipolar
rows commutes with the group of the scaffold. -/
theorem not_equiv_polar_antipolar :
    ¬ ∃ φ : polarRows ≃ antipolarRows, ∀ (g : (lSpec (Fin 3)).G) w, φ (g • w) = g • φ w := by
  rintro ⟨φ, hφ⟩
  let a : antipolarRows := ⟨antipolarRow, ColumnarSpec.mem_generated_singleton.2 ⟨1, one_smul _ _⟩⟩
  obtain ⟨x, hx⟩ := ColumnarSpec.mem_generated_singleton.1 (φ.symm a).2
  obtain ⟨g, hg⟩ := stab_ne x
  apply hg
  rw [hx]
  have key : ∀ w : polarRows, g • w = w ↔ g • φ w = φ w := fun w => by
    rw [← hφ]; exact φ.injective.eq_iff.symm
  have := key (φ.symm a)
  rw [φ.apply_symm_apply] at this
  exact (Subtype.ext_iff.symm.trans this).trans Subtype.ext_iff

/-- **The same counts, by the twisted bijection**: for every number of
layers, as many stacks of antipolar layers as of polar ones. -/
theorem orbits_antipolar_eq' (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (lSpec (Fin 3)).G (polarRows.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (lSpec (Fin 3)).G (antipolarRows.chains n))) :=
  ColumnarSpec.card_orbits_twist (S := lSpec (Fin 3)) swapMzInv
    (fun _ => ColumnarSpec.mem_generated_singleton) (fun _ => ColumnarSpec.mem_generated_singleton)
    stab_swapMzInv (fun k g => congrArg (flipLayers k) (eps_swapFun g)) n

end Strata.Instances.PbO
