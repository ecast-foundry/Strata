module

public import Strata.Instances.Square.Spec
public import Strata.Alphabets.Slots
public import Strata.Framework.Restrict

/-!
# The PbO-type cell: the group of the scaffold

Layers of the PbO/FeSe structure type (layer group P4/nmm) project, in
their square cell of side `a`, onto the four positions `(0,0)`, `(½,0)`,
`(½,½)`, `(0,½)` of the square net of side `a/2`: in FeSe, Fe on two of
them and Se, above and below the plane, on the other two. No species is
attached to a site; species are data of the alphabet (ADR-0017).

The group of the scaffold, modulo the lattice, is `T ⋊ 4/mmm`, with
`T = (ℤ/2)²` the translations by half a lattice vector and `4/mmm` the
point group. It acts

- on the four sites as `D₄`, the symmetries of the small square
  (`d4Act` of the square cell, sites numbered cyclically
  `0 = (0,0)`, `1 = (½,0)`, `2 = (½,½)`, `3 = (0,½)`);
- on displacement vectors through its linear part in
  `4/mmm = D₄ × ⟨m_z⟩` (in-plane directions numbered
  `0 = +x`, `1 = +y`, `2 = −x`, `3 = −y`, acted on by `d4Act`);
- on the layers by reversal when it inverts `z`.

An element is determined by its action on the sites and its linear part
(both trivial means a translation fixing the sites, i.e. the identity
modulo the lattice), and the sites see the linear part only modulo 2,
that is, whether it exchanges the axes `x` and `y`. So the group is the
**fibre product** of the two copies of `D₄` over that `ℤ/2`, times
`⟨m_z⟩`: the pairs `(s, R)` with `ℓ s = χ R`. Order `8 · 8 / 2 · 2 = 64`.

The action on the sites is not faithful: `C₂z` fixes every site but turns
the in-plane displacements (`c2z`). This is why the PbO-type cell with
in-plane displacements needs a columnar spec of one group: its in-plane
symmetries act on the atoms.

## Main definitions

- `chi`, `ell : DihedralGroup 4 →* ℤ/2`: whether a symmetry exchanges the
  axes, for the point group (`chi`) and for the small square (`ell`).
- `G0`: the fibre product, `G = G0 × ℤ/2`, `PointGroup = D₄ × ℤ/2`.
- `siteAct`, `lin`, `eps`: the action on the sites, the linear part, and
  whether `z` is inverted.
- `pboSpec M Atom lin'`: the columnar spec over a slot model whose group
  `M.K` receives the point group through `lin'`.

## Main results

- `card_G`: `|G| = 64`.
- `exists_siteAct`: every symmetry of the small square comes from `G`.
- `c2z_siteAct`, `c2z_lin`: `C₂z` fixes the sites, not the displacements.
- `pboSpec_isFlip`: a flip spec through `eps`.
- `toSquare_surjective`: `G` maps onto `D₄ × ⟨m_z⟩`, the group of the
  square cell.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.PbO

open DihedralGroup Strata.Framework Strata.Alphabets

/-- `1` for an even index, `v` for an odd one. -/
def parity (i : ZMod 4) : Multiplicative (ZMod 2) := if i.val % 2 = 0 then 1 else Z2.v

/-- Whether a point-group symmetry exchanges the axes `x` and `y`: the
rotations by an odd multiple of 90° and the diagonal mirrors. -/
def chiFun : DihedralGroup 4 → Multiplicative (ZMod 2)
  | r i => parity i
  | sr i => parity i

/-- Whether a symmetry of the small square exchanges the axes: on the
corners `0 = (0,0)`, `1 = (½,0)`, `2 = (½,½)`, `3 = (0,½)`, `sr 0` is the
diagonal mirror fixing `0` and `2`, `sr 1` the mirror exchanging `0`, `3`. -/
def ellFun : DihedralGroup 4 → Multiplicative (ZMod 2)
  | r i => parity i
  | sr i => parity (i + 1)

/-- `chi` as a homomorphism. -/
def chi : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun := chiFun
  map_one' := by decide
  map_mul' := by decide

/-- `ell` as a homomorphism. -/
def ell : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun := ellFun
  map_one' := by decide
  map_mul' := by decide

/-- The compatibility of a site symmetry `s` and a linear part `R`. -/
def psi : DihedralGroup 4 × DihedralGroup 4 →* Multiplicative (ZMod 2) :=
  ell.comp (MonoidHom.fst _ _) * chi.comp (MonoidHom.snd _ _)

/-- **The fibre product**: the in-plane symmetries of the scaffold, as pairs
(site symmetry, in-plane linear part) that agree on exchanging the axes. -/
def G0 : Subgroup (DihedralGroup 4 × DihedralGroup 4) := psi.ker

instance : DecidablePred (· ∈ G0) := fun g =>
  decidable_of_iff (psi g = 1) MonoidHom.mem_ker.symm

/-- **The group of the scaffold**: the in-plane part times `⟨m_z⟩`. -/
abbrev G : Type := G0 × Multiplicative (ZMod 2)

/-- The point group `4/mmm = D₄ × ⟨m_z⟩`. -/
abbrev PointGroup : Type := DihedralGroup 4 × Multiplicative (ZMod 2)

/-- The action on the four sites. -/
def siteAct : G →* Equiv.Perm (Fin 4) :=
  Square.d4Act.comp ((MonoidHom.fst _ _).comp (G0.subtype.comp (MonoidHom.fst _ _)))

/-- The linear part, in the point group. -/
def lin : G →* PointGroup :=
  MonoidHom.prod ((MonoidHom.snd _ _).comp (G0.subtype.comp (MonoidHom.fst _ _)))
    (MonoidHom.snd _ _)

/-- Whether an element inverts `z` (turns the stack over). -/
def eps : G →* Multiplicative (ZMod 2) := MonoidHom.snd _ _

/-- `|G| = 64`. -/
theorem card_G : Fintype.card G = 64 := by decide

/-- **Every symmetry of the small square comes from the scaffold**: the
action on the sites is `D₄`. -/
theorem exists_siteAct (s : DihedralGroup 4) :
    ∃ g : G, eps g = 1 ∧ siteAct g = Square.d4Act s := by
  refine ⟨(⟨(s, if ell s = 1 then 1 else r 1), ?_⟩, 1), rfl, rfl⟩
  show psi _ = 1
  revert s
  decide

/-- The rotation `C₂z` by 180° about the `z` axis through a site. -/
def c2z : G := (⟨(1, r 2), by decide⟩, 1)

/-- `C₂z` fixes every site… -/
theorem c2z_siteAct : siteAct c2z = 1 := by decide

/-- …but its linear part is not trivial: it reverses the in-plane
displacements. -/
theorem c2z_lin : lin c2z ≠ 1 := by decide

/-- A symmetry of the small square, lifted to the in-plane part of the
scaffold (with a compatible linear part). -/
def lift (s : DihedralGroup 4) : G0 :=
  ⟨(s, if ell s = 1 then 1 else r 1), by
    show psi _ = 1
    revert s
    decide⟩

@[simp] lemma lift_fst (s : DihedralGroup 4) : (lift s).1.1 = s := rfl

/-- The action on the sites and on `z`, forgetting the in-plane linear part:
onto `D₄ × ⟨m_z⟩`, the group of the square cell. -/
def toSquare : G →* DihedralGroup 4 × Multiplicative (ZMod 2) :=
  MonoidHom.prod ((MonoidHom.fst _ _).comp (G0.subtype.comp (MonoidHom.fst _ _)))
    (MonoidHom.snd _ _)

lemma toSquare_surjective : Function.Surjective toSquare :=
  fun x => ⟨(lift x.1, x.2), rfl⟩

/-- **The columnar spec of the PbO-type cell** over a slot model `M`, whose
group receives the point group through `lin'` (for vertical slots, only
`m_z` acts; for in-plane displacements, all of `4/mmm`). -/
def pboSpec (M : SlotModel) (Atom : Type) (lin' : PointGroup →* M.K) : ColumnarSpec :=
  M.toColumnarSpec Atom 4 G siteAct (lin'.comp lin) (fun n => (flipLayers n).comp eps)

section Instances

variable {M : SlotModel} {Atom : Type} {lin' : PointGroup →* M.K}

instance : Fintype (pboSpec M Atom lin').G := inferInstanceAs (Fintype G)
instance : DecidableEq (pboSpec M Atom lin').G := inferInstanceAs (DecidableEq G)
instance [h : Fintype (M.Config Atom)] : Fintype (pboSpec M Atom lin').A := h
instance [h : DecidableEq (M.Config Atom)] : DecidableEq (pboSpec M Atom lin').A := h

end Instances

/-- The PbO-type cell is a flip spec through `eps`. -/
theorem pboSpec_isFlip (M : SlotModel) (Atom : Type) (lin' : PointGroup →* M.K) :
    (pboSpec M Atom lin').IsFlip eps :=
  fun _ => rfl

end Strata.Instances.PbO
