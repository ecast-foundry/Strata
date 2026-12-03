module

public import Strata.Instances.PbO.LayerGroup
public import Strata.Framework.Substrate

/-!
# The shift by one layer: a substrate, not one more layer

`orbits_fese_layer_eq_succ` says that `n` FeSe-type layers up to their
layer group are as many as `n + 1` up to the group of the scaffold. This
file says what is behind it.

1. **Registries distinguished = a stack on a substrate**
   (`orbits_fese_layer_eq_substrate`). The scaffold group moves an
   FeSe-type layer to each of its 4 positions, and the layer group is the
   stabilizer of one of them, so the stacks up to the layer group are the
   pairs (substrate layer, stack of `n`) up to the scaffold group
   (`card_orbits_prod_eq_stabilizer`). The substrate is not part of the
   stack: turning the stack over does not move it to the top.
2. **A substrate is not one more layer** (`not_equiv_substrate`). The
   pairs (substrate, one layer) and the stacks of two layers are not
   isomorphic `G`-sets: the `n`-glide perpendicular to `c` (the translation
   by `(½, ½)` followed by `m_z`) turns the stack over and fixes each of the
   4 positions, so it fixes 16 pairs but only 4 stacks of two layers.

So the shift is an equality of Burnside sums, not a bijection: for odd
`n = 2m + 1`, the 4 elements like the `n`-glide contribute `−48·4ᵐ` to the
difference of the two sums, and the 12 elements with profile `(0, 4)`
contribute `+48·4ᵐ`.

## Main definitions

- `nGlide`: the `n`-glide perpendicular to `c`.

## Main results

- **`orbits_fese_layer_eq_substrate`**: registries distinguished = on a
  substrate.
- `fixRows_nGlide`: the `n`-glide fixes the 4 positions of an FeSe-type
  layer.
- **`not_equiv_substrate`**: (substrate, 1 layer) and 2 layers are not
  isomorphic `G`-sets.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.PbO

open Strata.Framework DihedralGroup

/-- The FeSe-type row, as a valid row. -/
def feseBase : feseRows := ⟨feseRow, mem_generated_single.2 ⟨1, one_smul _ _⟩⟩

/-- **Registries distinguished = a stack on a substrate**: `n` FeSe-type
layers up to their layer group are the pairs (substrate layer, stack of
`n`) up to the group of the scaffold. -/
theorem orbits_fese_layer_eq_substrate (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel ((vSpec (Fin 3)).restrict feseLayerGroup).G
        ((feseRows.restrict feseLayerGroup).chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (vSpec (Fin 3)).G (feseRows × feseRows.chains n))) := by
  rw [card_orbits_prod_eq_stabilizer feseBase
    (fun x => (mem_generated_single.1 x.2).imp fun g hg => Subtype.ext hg) feseLayerGroup
    (fun g => MulAction.mem_stabilizer_iff.trans ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩)]
  exact card_orbits_eq_of_surjective (MonoidHom.id _) Function.surjective_id
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun _ _ => rfl)

/-- **The `n`-glide** perpendicular to `c`: the translation by `(½, ½)`
(the half-turn `r 2` of the small square) followed by `m_z`. -/
def nGlide : (vSpec (Fin 3)).G := (⟨(r 2, 1), by decide⟩, Z2.v)

lemma eps_nGlide : eps nGlide ≠ 1 := by decide

/-- The `n`-glide fixes each of the 4 positions of an FeSe-type layer. -/
lemma fixRows_nGlide : ColumnarSpec.fixRows feseRows nGlide = 4 := by
  rw [ColumnarSpec.fixRows_eq_orbitFix feseRows feseRow (fun _ => mem_generated_single)]
  decide +kernel

lemma fixRows_nGlide_sq : ColumnarSpec.fixRows feseRows (nGlide * nGlide) = 4 := by
  rw [ColumnarSpec.fixRows_eq_orbitFix feseRows feseRow (fun _ => mem_generated_single)]
  decide +kernel

/-- Fixed valid chains, as a subtype of the valid chains. -/
lemma natCard_fixed_chains (g : (vSpec (Fin 3)).G) (k : ℕ) :
    Nat.card {c : feseRows.chains k // g • c = c} = ColumnarSpec.fixCount eps feseRows k g := by
  rw [← ColumnarSpec.card_fixed_flip eps feseRows (pboSpec_isFlip _ _ _) k g]
  exact Nat.card_congr
    { toFun := fun c => ⟨c.1.1, c.1.2, congrArg Subtype.val c.2⟩
      invFun := fun c => ⟨⟨c.1, c.2.1⟩, Subtype.ext c.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **A substrate is not one more layer**: no bijection between the pairs
(substrate, one layer) and the stacks of two layers commutes with the
group of the scaffold. -/
theorem not_equiv_substrate :
    ¬ ∃ φ : (feseRows × feseRows.chains 1) ≃ feseRows.chains 2,
      ∀ (g : (vSpec (Fin 3)).G) p, φ (g • p) = g • φ p := by
  rintro ⟨φ, hφ⟩
  have hfix : Nat.card {p : feseRows × feseRows.chains 1 // nGlide • p = p} =
      Nat.card {c : feseRows.chains 2 // nGlide • c = c} :=
    Nat.card_congr (φ.subtypeEquiv fun p => by rw [← hφ]; exact φ.injective.eq_iff.symm)
  have hprod : Nat.card {p : feseRows × feseRows.chains 1 // nGlide • p = p} =
      Nat.card {x : feseRows // nGlide • x = x} *
        Nat.card {c : feseRows.chains 1 // nGlide • c = c} := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun p => (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
        invFun := fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hprod, ColumnarSpec.natCard_fixRows, natCard_fixed_chains, natCard_fixed_chains] at hfix
  simp only [ColumnarSpec.fixCount, fixRows_nGlide, fixRows_nGlide_sq] at hfix
  norm_num at hfix
  exact eps_nGlide hfix

end Strata.Instances.PbO
