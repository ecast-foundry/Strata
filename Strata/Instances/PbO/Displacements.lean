module

public import Strata.Instances.PbO.Vertical
public import Strata.Framework.AlphabetMap
public import Mathlib.Tactic.DeriveFintype

/-!
# The PbO-type cell with in-plane displacements

The displacement slots `D = {0, −z, +z, +x, +y, −x, −y}`, closed under the
point group `4/mmm`, which acts on them through the linear part of each
operation: `D₄` turns the in-plane directions (`d4Perm`, directions
numbered `0 = +x`, `1 = +y`, `2 = −x`, `3 = −y`), `m_z` exchanges `±z`.
As for the heights (`heightSlots 1`), two atoms may share a column only
above and below the plane (`±z`); the plane and the in-plane
displacements are exclusive.

Now the whole group of order 64 acts on the atoms: `C₂z` fixes every site
but turns an atom displaced along `+x` into one displaced along `−x`
(`c2z_moves`). No product spec models this cell.

The vertical slots embed (`vert`: heights `−, 0, +` to `−z, 0, +z`),
equivariantly and injectively, so every row system of the vertical cell
has **the same orbit counts** in the displacement cell
(`card_orbits_vertRows`, through `RowSystem.card_orbits_map`): together
with `card_orbits_vertical`, the square cell, the vertical PbO-type cell
and the displacement cell agree on every vertical option.

## Main definitions

- `Disp`, `dispModel`: the displacement slots and their slot model.
- `lSpec Atom`: the PbO-type cell with displacement slots.
- `vert`, `vertRows R`: the vertical configurations and row systems,
  embedded.

## Main results

- `c2z_moves`: `C₂z` acts on the atoms although it fixes the sites.
- **`card_orbits_vertRows`**: the embedding keeps every orbit count.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.PbO

open DihedralGroup Strata.Framework Strata.Alphabets

/-- **The displacement slots**: none, `∓z`, and the four in-plane
directions. -/
inductive Disp
  | zero
  | down
  | up
  | lat (i : ZMod 4)
  deriving DecidableEq, Fintype

/-- The point group acting on the displacements through its linear part. -/
def dispSmul (p : PointGroup) : Disp → Disp
  | .zero => .zero
  | .down => if p.2 = 1 then .down else .up
  | .up => if p.2 = 1 then .up else .down
  | .lat i => .lat (Square.d4Perm p.1 i)

lemma dispSmul_one : ∀ d, dispSmul 1 d = d := by decide

lemma dispSmul_mul : ∀ p q d, dispSmul (p * q) d = dispSmul p (dispSmul q d) := by decide

instance : MulAction PointGroup Disp where
  smul := dispSmul
  one_smul := dispSmul_one
  mul_smul := dispSmul_mul

/-- Two slots of one column may both be occupied only above and below the
plane. -/
def dispCompatible (s t : Disp) : Prop :=
  (s = .down ∨ s = .up) ∧ (t = .down ∨ t = .up)

instance : DecidableRel dispCompatible := fun s t => by
  unfold dispCompatible; infer_instance

lemma dispCompatible_iff :
    ∀ (p : PointGroup) (s t : Disp), dispCompatible (p • s) (p • t) ↔ dispCompatible s t := by
  decide

/-- **The displacement slot model.** -/
def dispModel : SlotModel :=
  SlotModel.ofMulAction PointGroup Disp dispCompatible dispCompatible_iff

instance : Fintype dispModel.Slot := inferInstanceAs (Fintype Disp)
instance : DecidableEq dispModel.Slot := inferInstanceAs (DecidableEq Disp)
instance : DecidableRel dispModel.compatible := inferInstanceAs (DecidableRel dispCompatible)
instance (Atom : Type) [DecidableEq Atom] : DecidableEq (dispModel.Config Atom) := by
  unfold SlotModel.Config; infer_instance

variable (Atom : Type)

/-- **The PbO-type cell with displacement slots**: the whole point group
acts on the atoms. -/
abbrev lSpec : ColumnarSpec := pboSpec dispModel Atom (MonoidHom.id PointGroup)

instance : Fintype (lSpec Atom).G := inferInstanceAs (Fintype G)
instance : DecidableEq (lSpec Atom).G := inferInstanceAs (DecidableEq G)
instance [DecidableEq Atom] : DecidableEq (lSpec Atom).A :=
  inferInstanceAs (DecidableEq (dispModel.Config Atom))

/-- A height slot. -/
abbrev hslot (i : Fin 3) : (heightSlots 1).Slot := i

/-- **The vertical configurations, embedded**: heights `−, 0, +` go to
`−z, 0, +z`. -/
def vert (c : (heightSlots 1).Config Atom) : dispModel.Config Atom :=
  ⟨fun d => match d with
    | .down => c.1 (hslot 0)
    | .zero => c.1 (hslot 1)
    | .up => c.1 (hslot 2)
    | .lat _ => none, by
    have key : ∀ a b : Fin 3, a ≠ b → (c.1 (hslot a)).isSome → (c.1 (hslot b)).isSome →
        a.val ≠ 1 ∧ b.val ≠ 1 := fun a b hab ha hb => c.2 _ _ hab ha hb
    intro s t hst hs ht
    rcases s with _ | _ | _ | i <;> rcases t with _ | _ | _ | j <;> dsimp only at hs ht
    all_goals first
      | exact absurd rfl hst
      | simp at hs
      | simp at ht
      | exact absurd rfl (key 1 0 (by decide) hs ht).1
      | exact absurd rfl (key 1 2 (by decide) hs ht).1
      | exact absurd rfl (key 0 1 (by decide) hs ht).2
      | exact absurd rfl (key 2 1 (by decide) hs ht).2
      | (show dispCompatible _ _; unfold dispCompatible; simp)⟩

variable {Atom}

lemma vert_injective : Function.Injective (vert Atom) := fun c d h => by
  apply SlotModel.Config.ext
  intro s
  have h0 := congrArg (fun x => x.1 Disp.down) h
  have h1 := congrArg (fun x => x.1 Disp.zero) h
  have h2 := congrArg (fun x => x.1 Disp.up) h
  fin_cases s
  exacts [h0, h1, h2]

lemma dispSmul_inv_one_down :
    ∀ R : DihedralGroup 4, dispSmul ((R, 1) : PointGroup)⁻¹ .down = .down := by decide

lemma dispSmul_inv_one_up :
    ∀ R : DihedralGroup 4, dispSmul ((R, 1) : PointGroup)⁻¹ .up = .up := by decide

/-- `vert` commutes with the actions of the scaffold. -/
lemma vert_smul (g : (vSpec Atom).G) (c : (vSpec Atom).A) :
    vert Atom ((vSpec Atom).tokenAct g c) = (lSpec Atom).tokenAct g (vert Atom c) := by
  apply SlotModel.Config.ext
  intro d
  obtain ⟨g0, t⟩ := g
  rcases Z2.eq_one_or_eq_v t with rfl | rfl
  · have h1 : (vSpec Atom).tokenAct (g0, 1) = 1 :=
      show (heightSlots 1).configPerm Atom 1 = 1 from map_one _
    rw [h1, Equiv.Perm.one_apply]
    rcases d with _ | _ | _ | i
    · rfl
    · exact congrArg (fun d => (vert Atom c).1 d) (dispSmul_inv_one_down _).symm
    · exact congrArg (fun d => (vert Atom c).1 d) (dispSmul_inv_one_up _).symm
    · rfl
  · rcases d with _ | _ | _ | i <;> rfl

/-- A row system of the vertical cell, in the displacement cell. -/
def vertRows (R : RowSystem (vSpec Atom)) : RowSystem (lSpec Atom) :=
  RowSystem.map (S := vSpec Atom) (β := (lSpec Atom).tokenAct) R vert_smul

/-- **Embedding the vertical slots keeps every count.** -/
theorem card_orbits_vertRows (R : RowSystem (vSpec Atom)) (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (vSpec Atom).G (R.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (lSpec Atom).G ((vertRows R).chains n))) :=
  (RowSystem.card_orbits_map (S := vSpec Atom) (β := (lSpec Atom).tokenAct) R vert_smul
    vert_injective n :)

/-! ## Atoms displaced in the plane -/

/-- Fe displaced along the in-plane direction `i`. -/
def feLat (i : ZMod 4) : dispModel.Config (Fin 3) :=
  ⟨fun (d : Disp) => if d = .lat i then some 0 else none, by
    unfold SlotModel.Admissible; revert i; decide⟩

/-- **`C₂z` acts on the atoms**: it turns Fe displaced along `+x` into Fe
displaced along `−x`, although it fixes every site (`c2z_siteAct`). -/
theorem c2z_moves : (show dispModel.Config (Fin 3) from (lSpec (Fin 3)).tokenAct c2z (feLat 0)) =
    feLat 2 := by
  decide

end Strata.Instances.PbO
