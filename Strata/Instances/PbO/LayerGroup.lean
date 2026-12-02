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
  P4/nmm modulo its lattice (`card_feseLayer`). Its `n`-glide, inversion
  and `-4` turn the stack over.
- For a Janus layer it has order 8, P4mm: no element turns a Janus layer
  over (`card_janusLayer`).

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
- `feseLayer`, `janusLayer`.

## Main results

- `card_feseLayer`, `card_janusLayer`: 16 and 8.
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
abbrev feseLayer : Subgroup (vSpec (Fin 3)).G := layerGroup feseRow

/-- The group of a Janus layer: P4mm modulo its lattice. -/
abbrev janusLayer : Subgroup (vSpec (Fin 3)).G := layerGroup janusRow

theorem card_feseLayer : Fintype.card feseLayer = 16 := by decide +kernel

theorem card_janusLayer : Fintype.card janusLayer = 8 := by decide +kernel

/-- The profile of FeSe-type layers under their layer group. -/
def profileFeSeLayer : Multiset (Bool × ℕ × ℕ) :=
  Multiset.replicate 4 (true, 4, 4) + Multiset.replicate 4 (false, 4, 4) +
  Multiset.replicate 4 (true, 2, 4) + Multiset.replicate 4 (false, 2, 4)

/-- The profile of Janus layers under their layer group. -/
def profileJanusLayer : Multiset (Bool × ℕ × ℕ) :=
  Multiset.replicate 4 (true, 8, 8) + Multiset.replicate 4 (true, 4, 8)

theorem profile_feseLayer :
    (Finset.univ : Finset ((vSpec (Fin 3)).restrict feseLayer).G).val.map
        (((vSpec (Fin 3)).restrict feseLayer).profile (eps.comp feseLayer.subtype)
          (feseRows.restrict feseLayer)) =
      profileFeSeLayer := by
  refine Eq.trans (ColumnarSpec.profile_restrict (ε := eps) (H := feseLayer) feseRows) ?_
  simp only [ColumnarSpec.profile,
    ColumnarSpec.fixRows_eq_orbitFix feseRows feseRow (fun _ => mem_generated_single)]
  decide +kernel

theorem profile_janusLayer :
    (Finset.univ : Finset ((vSpec (Fin 3)).restrict janusLayer).G).val.map
        (((vSpec (Fin 3)).restrict janusLayer).profile (eps.comp janusLayer.subtype)
          (janusRows.restrict janusLayer)) =
      profileJanusLayer := by
  refine Eq.trans (ColumnarSpec.profile_restrict (ε := eps) (H := janusLayer) janusRows) ?_
  simp only [ColumnarSpec.profile,
    ColumnarSpec.fixRows_eq_orbitFix janusRows janusRow (fun _ => mem_generated_single)]
  decide +kernel

/-- **Stacks of FeSe-type layers, registries distinguished**, for every `n`. -/
theorem orbits_fese_layer (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel ((vSpec (Fin 3)).restrict feseLayer).G
        ((feseRows.restrict feseLayer).chains n))) * 4 =
      4 ^ n + 2 ^ n + 4 ^ (n / 2) * 4 ^ (n % 2) + 4 ^ (n / 2) * 2 ^ (n % 2) := by
  have h := ((vSpec (Fin 3)).restrict feseLayer).burnside_profile (eps.comp feseLayer.subtype)
    (feseRows.restrict feseLayer) ((pboSpec_isFlip _ _ _).restrict feseLayer) n
  rw [profile_feseLayer, Nat.card_eq_fintype_card (α := ((vSpec (Fin 3)).restrict feseLayer).G), show Fintype.card
    ((vSpec (Fin 3)).restrict feseLayer).G = 16 from card_feseLayer] at h
  simp only [profileFeSeLayer, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, ColumnarSpec.fixOfProfile, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul] at h
  omega

/-- **Stacks of Janus layers, registries distinguished**, for every `n`. -/
theorem orbits_janus_layer (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel ((vSpec (Fin 3)).restrict janusLayer).G
        ((janusRows.restrict janusLayer).chains n))) * 2 =
      8 ^ n + 4 ^ n := by
  have h := ((vSpec (Fin 3)).restrict janusLayer).burnside_profile (eps.comp janusLayer.subtype)
    (janusRows.restrict janusLayer) ((pboSpec_isFlip _ _ _).restrict janusLayer) n
  rw [profile_janusLayer, Nat.card_eq_fintype_card (α := ((vSpec (Fin 3)).restrict janusLayer).G), show Fintype.card
    ((vSpec (Fin 3)).restrict janusLayer).G = 8 from card_janusLayer] at h
  simp only [profileJanusLayer, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, ColumnarSpec.fixOfProfile, ite_true, smul_eq_mul] at h
  omega

/-- **The shift by one layer**: for `n ≥ 1`, as many stacks of `n` FeSe-type
layers up to their layer group as stacks of `n + 1` up to the group of the
scaffold. -/
theorem orbits_fese_layer_eq_succ (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel ((vSpec (Fin 3)).restrict feseLayer).G
        ((feseRows.restrict feseLayer).chains n))) =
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
    simp only [pow_succ, pow_zero, pow_one] at h1 h2
    omega
  · have e1 : (2 * j + 1) / 2 = j := by omega
    have e2 : (2 * j + 1) % 2 = 1 := by omega
    have e3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have e4 : (2 * j + 1 + 1) % 2 = 0 := by omega
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    simp only [pow_succ, pow_zero, pow_one] at h1 h2
    omega

end Strata.Instances.PbO
