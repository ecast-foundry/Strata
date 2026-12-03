module

public import Strata.Framework.ProductSpec
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi

/-!
# Slots: token alphabets derived from local configurations

A token is not a primitive symbol: it records how a single site of a layer
is decorated. The **slot model** makes this explicit. Each site offers a
finite set of *slots* (vertical positions, e.g. above / in / below the
plane); some pairs of slots cannot be occupied together; a group `K`
(the vertical symmetries of the layer) permutes the slots. A *local
configuration* places at most one atom in each slot, respecting the
exclusions; `K` acts on configurations by moving the slots.

The token alphabet of a material is then **derived** as the set of local
configurations, with its `K`-action, instead of being chosen by hand.
`Instances/JAM/Slots.lean` shows that the extended JAM alphabet
(`zero`, `±a`, `*a`, `(+a−b)`) with its sign involution is exactly the
configuration space of the slot model `{+, 0, −}` with `0` excluding `±`.

This is Theorem A of the theory of alphabets: alphabet = configuration
space of a slot model, equivariantly.

## Main definitions

- `SlotModel`: slots, a `K`-invariant compatibility relation, and the
  action `slotAct : K →* Perm Slot`.
- `SlotModel.ofMulAction K D compatible`: the slot model of an action of
  `K` on `D` (e.g. displacement vectors under a point group).
- `SlotModel.Admissible`: occupied slots are pairwise compatible.
- `SlotModel.Config M Atom`: the admissible configurations, with the
  action of `K` (`(h • c) s = c (h⁻¹ • s)`).
- `SlotModel.configPerm`: the action as a homomorphism
  `K →* Perm (Config M Atom)`, ready to be the `tokenAct` of a
  `ProductSpec`.
- `SlotModel.toSpec`: the product spec whose alphabet is derived from the
  slot model.
- `SlotModel.toColumnarSpec`: the same for one group `G`, acting on the
  slots through `lin : G →* K` (in-plane displacements, ADR-0017);
  `toSpec_toSpec`: the product case is an instance of it.

## References

- [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md),
  [ADR-0017](../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Alphabets

/-- A **slot model**: the local structure of one site of a layer. -/
structure SlotModel where
  /-- The slots of a site (e.g. vertical positions). -/
  Slot : Type
  /-- The group of vertical symmetries of the layer. -/
  K : Type
  [instGroupK : Group K]
  /-- Which pairs of distinct slots may be occupied together. -/
  compatible : Slot → Slot → Prop
  /-- The action of `K` on the slots. -/
  slotAct : K →* Equiv.Perm Slot
  /-- `K` preserves compatibility. -/
  compatible_iff : ∀ (h : K) (s t : Slot), compatible (slotAct h s) (slotAct h t) ↔ compatible s t

attribute [instance] SlotModel.instGroupK

/-- **The slot model of an action**: a group `K` acting on a set of slots
(e.g. the point group acting on a set of displacement vectors closed under
it), with an invariant compatibility relation. -/
def SlotModel.ofMulAction (K D : Type) [Group K] [MulAction K D] (compatible : D → D → Prop)
    (h : ∀ (x : K) (s t : D), compatible (x • s) (x • t) ↔ compatible s t) : SlotModel where
  Slot := D
  K := K
  compatible := compatible
  slotAct := MulAction.toPermHom K D
  compatible_iff := h

namespace SlotModel

variable (M : SlotModel) (Atom : Type)

/-- A configuration is admissible if any two distinct occupied slots are
compatible. -/
def Admissible (c : M.Slot → Option Atom) : Prop :=
  ∀ s t, s ≠ t → (c s).isSome → (c t).isSome → M.compatible s t

/-- The **local configurations**: admissible assignments of at most one atom
to each slot. These are the tokens. -/
def Config : Type := {c : M.Slot → Option Atom // M.Admissible Atom c}

variable {M Atom}

lemma admissible_comp (h : M.K) {c : M.Slot → Option Atom} (hc : M.Admissible Atom c) :
    M.Admissible Atom (fun s => c ((M.slotAct h)⁻¹ s)) := by
  intro s t hst hs ht
  have hne : (M.slotAct h)⁻¹ s ≠ (M.slotAct h)⁻¹ t := fun e => hst ((M.slotAct h)⁻¹.injective e)
  have := hc _ _ hne hs ht
  rw [← M.compatible_iff h] at this
  simpa using this

/-- `K` acts on configurations by moving the slots. -/
instance : MulAction M.K (M.Config Atom) where
  smul h c := ⟨fun s => c.1 ((M.slotAct h)⁻¹ s), admissible_comp h c.2⟩
  one_smul c := Subtype.ext (funext fun s => by
    show c.1 ((M.slotAct 1)⁻¹ s) = c.1 s
    simp)
  mul_smul g h c := Subtype.ext (funext fun s => by
    show c.1 ((M.slotAct (g * h))⁻¹ s) = c.1 ((M.slotAct h)⁻¹ ((M.slotAct g)⁻¹ s))
    simp [Equiv.Perm.mul_apply])

lemma smul_apply (h : M.K) (c : M.Config Atom) (s : M.Slot) :
    (h • c).1 s = c.1 ((M.slotAct h)⁻¹ s) := rfl

@[ext] lemma Config.ext {c d : M.Config Atom} (h : ∀ s, c.1 s = d.1 s) : c = d :=
  Subtype.ext (funext h)

variable (M Atom)

/-- The action of `K` on configurations, as a homomorphism into the
permutations of the alphabet (the `tokenAct` of a columnar spec). -/
def configPerm : M.K →* Equiv.Perm (M.Config Atom) := MulAction.toPermHom M.K (M.Config Atom)

instance [Fintype M.Slot] [DecidableEq M.Slot] [Fintype Atom] [DecidableEq Atom]
    [DecidableRel M.compatible] : Fintype (M.Config Atom) := by
  unfold Config Admissible
  infer_instance

/-- **The columnar spec with a derived alphabet**: the atoms of the chains
are the local configurations of the slot model, and `K` acts on them
through the slots. The site data (`r`, `P`, `siteAct`) and the action on
the layers are supplied separately. -/
def toSpec (r : ℕ) (P : Type) [Group P] (siteAct : P →* Equiv.Perm (Fin r))
    (layerAct : (n : ℕ) → M.K →* Equiv.Perm (Fin n)) : Framework.ProductSpec where
  A := M.Config Atom
  r := r
  P := P
  K := M.K
  siteAct := siteAct
  tokenAct := M.configPerm Atom
  layerAct := layerAct

/-- **The columnar spec of one group with a derived alphabet** (ADR-0017):
the atoms are the local configurations of the slot model, and `G` acts on
them through `lin : G →* K`, its action on the slots (for displacement
slots, the linear part of each operation, which turns in-plane
displacements). The action on the sites and on the layers is supplied
separately; nothing forces `G` to split as a product. -/
def toColumnarSpec (r : ℕ) (G : Type) [Group G] (siteAct : G →* Equiv.Perm (Fin r))
    (lin : G →* M.K) (layerAct : (n : ℕ) → G →* Equiv.Perm (Fin n)) :
    Framework.ColumnarSpec where
  A := M.Config Atom
  r := r
  G := G
  siteAct := siteAct
  tokenAct := (M.configPerm Atom).comp lin
  layerAct := layerAct

/-- The product spec of a slot model is its one-group spec with
`G = P × K`, the slots moved by the second factor. -/
lemma toSpec_toSpec (r : ℕ) (P : Type) [Group P] (siteAct : P →* Equiv.Perm (Fin r))
    (layerAct : (n : ℕ) → M.K →* Equiv.Perm (Fin n)) :
    (M.toSpec Atom r P siteAct layerAct).toSpec =
      M.toColumnarSpec Atom r (P × M.K) (siteAct.comp (MonoidHom.fst _ _)) (MonoidHom.snd _ _)
        (fun n => (layerAct n).comp (MonoidHom.snd _ _)) :=
  rfl

end SlotModel

end Strata.Alphabets
