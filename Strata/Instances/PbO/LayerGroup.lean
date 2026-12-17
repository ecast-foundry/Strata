module

public import Strata.Instances.PbO.Stacks
public import Strata.Framework.Restrict

/-!
# The group of one layer: registries distinguished

The group of the scaffold identifies stacks that differ by where the
origin is. The **group of one layer** does not: it is the stabilizer of
the layer's row in the group of the scaffold, a subgroup, and the stacks
counted up to it are the stacks counted with the registry of the first
choice of origin kept (ADR-0017, §1: every criterion of equivalence is a
subgroup).

- For an FeSe-type layer the stabilizer has order 16: the layer group
  P4/nmm modulo its lattice (`card_feseLayerGroup`). Its `n`-glide, inversion
  and `-4` turn the stack over.
- For a Janus layer it has order 8, P4mm: no element turns a Janus layer
  over (`card_janusLayerGroup`).

The restriction has the same valid rows, so its profile is the profile of
the scaffold group at the elements of the subgroup
(`ColumnarSpec.profile_restrict`), again computed by the kernel on the
group. For every `n` (no `0ⁿ` terms):

- FeSe-type: `4 · N = 4ⁿ + 2ⁿ + 4^⌊n/2⌋·4^(n mod 2) + 4^⌊n/2⌋·2^(n mod 2)`,
  3, 7, 24, 76 for `n = 1, 2, 3, 4`, against 1, 3, 7, 24 for the
  scaffold: **one layer under the group of one layer counts as one more
  layer under the group of the scaffold** (`orbits_fese_layer_eq_succ`,
  proved from the two closed forms; it fails for Janus layers, 6 against 9
  for `n = 1`);
- Janus: `2 · N = 8ⁿ + 4ⁿ`, 6, 40, 288, 2176.

## Main definitions

- `layerGroup b`: the stabilizer of a row in the group of the scaffold.
- `feseLayerGroup`, `janusLayerGroup`.

## Main results

- `card_feseLayerGroup`, `card_janusLayerGroup`: 16 and 8.
- **`orbits_fese_layer`**, **`orbits_janus_layer`**: the closed forms.
- **`orbits_fese_layer_eq_succ`**: `n` FeSe-type layers up to the layer
  group are as many as `n + 1` up to the scaffold group.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.PbO

open Strata.Framework

/-- **The group of one layer**: the symmetries of the scaffold that fix the
row `b`. -/
abbrev layerGroup (b : (vSpec (Fin 3)).Row) : Subgroup (vSpec (Fin 3)).G :=
  MulAction.stabilizer (vSpec (Fin 3)).G b

instance (b : (vSpec (Fin 3)).Row) : DecidablePred (· ∈ layerGroup b) := fun g =>
  decidable_of_iff (g • b = b) MulAction.mem_stabilizer_iff.symm

instance (b : (vSpec (Fin 3)).Row) : Fintype ((vSpec (Fin 3)).restrict (layerGroup b)).G :=
  inferInstanceAs (Fintype (layerGroup b))

/-- The group of an FeSe-type layer: P4/nmm modulo its lattice. -/
abbrev feseLayerGroup : Subgroup (vSpec (Fin 3)).G := layerGroup feseRow

/-- The group of a Janus layer: P4mm modulo its lattice. -/
abbrev janusLayerGroup : Subgroup (vSpec (Fin 3)).G := layerGroup janusRow

theorem card_feseLayerGroup : Fintype.card feseLayerGroup = 16 := by decide +kernel

theorem card_janusLayerGroup : Fintype.card janusLayerGroup = 8 := by decide +kernel

/-- The profile of FeSe-type layers under their layer group. -/
def profileFeSeLayerGroup : Multiset (Bool × ℕ × ℕ) :=
  Multiset.replicate 4 (true, 4, 4) + Multiset.replicate 4 (false, 4, 4) +
  Multiset.replicate 4 (true, 2, 4) + Multiset.replicate 4 (false, 2, 4)

/-- The profile of Janus layers under their layer group. -/
def profileJanusLayerGroup : Multiset (Bool × ℕ × ℕ) :=
  Multiset.replicate 4 (true, 8, 8) + Multiset.replicate 4 (true, 4, 8)

theorem profile_feseLayerGroup :
    (Finset.univ : Finset ((vSpec (Fin 3)).restrict feseLayerGroup).G).val.map
        (((vSpec (Fin 3)).restrict feseLayerGroup).profile (eps.comp feseLayerGroup.subtype)
          (feseRows.restrict feseLayerGroup)) =
      profileFeSeLayerGroup := by
  refine Eq.trans (ColumnarSpec.profile_restrict (ε := eps) (H := feseLayerGroup) feseRows) ?_
  simp only [ColumnarSpec.profile,
    ColumnarSpec.fixRows_eq_orbitFix feseRows feseRow (fun _ => ColumnarSpec.mem_generated_singleton)]
  decide +kernel

theorem profile_janusLayerGroup :
    (Finset.univ : Finset ((vSpec (Fin 3)).restrict janusLayerGroup).G).val.map
        (((vSpec (Fin 3)).restrict janusLayerGroup).profile (eps.comp janusLayerGroup.subtype)
          (janusRows.restrict janusLayerGroup)) =
      profileJanusLayerGroup := by
  refine Eq.trans (ColumnarSpec.profile_restrict (ε := eps) (H := janusLayerGroup) janusRows) ?_
  simp only [ColumnarSpec.profile,
    ColumnarSpec.fixRows_eq_orbitFix janusRows janusRow (fun _ => ColumnarSpec.mem_generated_singleton)]
  decide +kernel

/-- **Stacks of FeSe-type layers, registries distinguished**, for every `n`. -/
theorem orbits_fese_layer (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel ((vSpec (Fin 3)).restrict feseLayerGroup).G
        ((feseRows.restrict feseLayerGroup).chains n))) * 4 =
      4 ^ n + 2 ^ n + 4 ^ (n / 2) * 4 ^ (n % 2) + 4 ^ (n / 2) * 2 ^ (n % 2) := by
  have h := ((vSpec (Fin 3)).restrict feseLayerGroup).burnside_profile (eps.comp feseLayerGroup.subtype)
    (feseRows.restrict feseLayerGroup) ((pboSpec_isFlip _ _ _).restrict feseLayerGroup) n
  rw [profile_feseLayerGroup, Nat.card_eq_fintype_card (α := ((vSpec (Fin 3)).restrict feseLayerGroup).G), show Fintype.card
    ((vSpec (Fin 3)).restrict feseLayerGroup).G = 16 from card_feseLayerGroup] at h
  simp only [profileFeSeLayerGroup, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, ColumnarSpec.fixOfProfile, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul] at h
  omega

/-- **Stacks of Janus layers, registries distinguished**, for every `n`. -/
theorem orbits_janus_layer (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel ((vSpec (Fin 3)).restrict janusLayerGroup).G
        ((janusRows.restrict janusLayerGroup).chains n))) * 2 =
      8 ^ n + 4 ^ n := by
  have h := ((vSpec (Fin 3)).restrict janusLayerGroup).burnside_profile (eps.comp janusLayerGroup.subtype)
    (janusRows.restrict janusLayerGroup) ((pboSpec_isFlip _ _ _).restrict janusLayerGroup) n
  rw [profile_janusLayerGroup, Nat.card_eq_fintype_card (α := ((vSpec (Fin 3)).restrict janusLayerGroup).G), show Fintype.card
    ((vSpec (Fin 3)).restrict janusLayerGroup).G = 8 from card_janusLayerGroup] at h
  simp only [profileJanusLayerGroup, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, ColumnarSpec.fixOfProfile, ite_true, smul_eq_mul] at h
  omega

/-- **The shift by one layer**: for `n ≥ 1`, as many stacks of `n` FeSe-type
layers up to their layer group as stacks of `n + 1` up to the group of the
scaffold. -/
theorem orbits_fese_layer_eq_succ (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel ((vSpec (Fin 3)).restrict feseLayerGroup).G
        ((feseRows.restrict feseLayerGroup).chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (vSpec (Fin 3)).G (feseRows.chains (n + 1)))) := by
  have h1 := orbits_fese_layer n
  have h2 := orbits_fese (n + 1) (by omega)
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e1 : 2 * j / 2 = j := by omega
    have e2 : 2 * j % 2 = 0 := by omega
    have e3 : (2 * j + 1) / 2 = j := by omega
    have e4 : (2 * j + 1) % 2 = 1 := by omega
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    simp only [pow_succ, pow_zero] at h1 h2
    omega
  · have e1 : (2 * j + 1) / 2 = j := by omega
    have e2 : (2 * j + 1) % 2 = 1 := by omega
    have e3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have e4 : (2 * j + 1 + 1) % 2 = 0 := by omega
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    simp only [pow_succ, pow_zero] at h1 h2
    omega

end Strata.Instances.PbO
