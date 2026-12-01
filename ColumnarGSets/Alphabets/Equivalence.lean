module

public import ColumnarGSets.Framework.FixedPoints
public import Mathlib.Logic.Equiv.Defs

/-!
# Equivalence of encodings (Theorem D, first part)

When do two encodings of a material describe the same `G`-set? There are
two levels:

- **row level**: a `G`-equivariant bijection between the valid rows;
- **chain level**: a `G`-equivariant bijection between the valid chains
  of a given number of layers `k`.

Row level implies chain level for every `k` (`Layered.map_equivariant`,
`chainsEquiv_of_rowsEquiv`). The converse fails: BPL and BU are not
row-level equivalent, yet the paper's Proposition 5.10 makes them
chain-level equivalent for even `k` (`Instances/JAM/Dichotomy.lean`).

Any equivariant bijection preserves the number of fixed points of every
group element (`natCard_fixed_eq`): these are the marks of the cyclic
subgroups, the easy direction of the paper's Lemma 4.5 (a `G`-set is
determined up to isomorphism by its marks). They are the tool to prove
that two encodings are **not** equivalent.

## Main definitions

- `IsEquivariant e`: `e (g • x) = g • e x`.
- `Layered G ρ Y`: maps `ι → Y` with `g` acting on values and moving the
  index by `ρ g` (the valid chains, abstractly: layers → valid rows).
- `Layered.map e`: apply `e` layer by layer.
- `RowSystem.chainsEquivLayered`: the valid chains of a spec are the
  layered maps into its valid rows.

## Main results

- `natCard_fixed_eq`: equivariant bijections preserve fixed-point counts.
- `Layered.map_equivariant`: row-level equivalence gives layered
  equivalence.
- `RowSystem.chainsEquivLayered_equivariant`.
- **`chainsEquiv_of_rowsEquiv`**: two row systems of one spec that are
  equivariantly equivalent have equivariantly equivalent chain sets, for
  every number of layers.

## References

- Paper §4, `lem:marks-class` (Lemma 4.5), Prop. 5.10 (`prop:bplbu`).
- Local notes `teoria-alfabetos.md` (Theorem D).
-/

@[expose] public section

namespace ColumnarGSets.Alphabets

open ColumnarGSets.Framework

section General

variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y]

/-- A bijection commuting with the action of `G`. -/
def IsEquivariant (e : X ≃ Y) : Prop := ∀ (g : G) (x : X), e (g • x) = g • e x

/-- **Equivariant bijections preserve fixed points** (the marks of cyclic
subgroups are invariants of the `G`-set). -/
theorem natCard_fixed_eq {e : X ≃ Y} (he : IsEquivariant (G := G) e) (g : G) :
    Nat.card {x : X // g • x = x} = Nat.card {y : Y // g • y = y} :=
  Nat.card_congr
    { toFun := fun x => ⟨e x.1, by rw [← he, x.2]⟩
      invFun := fun y => ⟨e.symm y.1, by
        apply e.injective
        rw [he, Equiv.apply_symm_apply, y.2]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

end General

/-! ## Layered `G`-sets -/

section Layered

/-- Maps from layers to `Y`, with `g` acting on the values and moving the
layers by `ρ g`: `(g • c) i = g • c ((ρ g)⁻¹ i)`. -/
@[nolint unusedArguments]
def Layered (G : Type*) [Group G] {ι : Type*} (_ρ : G →* Equiv.Perm ι) (Y : Type*) : Type _ :=
  ι → Y

variable {G : Type*} [Group G] {ι : Type*} {ρ : G →* Equiv.Perm ι} {Y : Type*} [MulAction G Y]

instance : MulAction G (Layered G ρ Y) where
  smul g c := fun i => g • (show ι → Y from c) ((ρ g)⁻¹ i)
  one_smul c := funext fun i => by
    show (1 : G) • (show ι → Y from c) ((ρ 1)⁻¹ i) = (show ι → Y from c) i
    simp
  mul_smul g h c := funext fun i => by
    show (g * h) • (show ι → Y from c) ((ρ (g * h))⁻¹ i) =
      g • (h • (show ι → Y from c) ((ρ h)⁻¹ ((ρ g)⁻¹ i)))
    simp [mul_smul, Equiv.Perm.mul_apply]

lemma Layered.smul_apply (g : G) (c : Layered G ρ Y) (i : ι) :
    (show ι → Y from g • c) i = g • (show ι → Y from c) ((ρ g)⁻¹ i) := rfl

variable {Y' : Type*} [MulAction G Y']

/-- Apply a bijection of rows layer by layer. -/
def Layered.map (e : Y ≃ Y') : Layered G ρ Y ≃ Layered G ρ Y' :=
  Equiv.arrowCongr (Equiv.refl ι) e

/-- **Row-level equivalence gives chain-level equivalence**, for any
action on the layers. -/
theorem Layered.map_equivariant {e : Y ≃ Y'} (he : IsEquivariant (G := G) e) :
    IsEquivariant (G := G) (Layered.map (ρ := ρ) e) := by
  intro g c
  funext i
  exact he g _

end Layered

/-! ## Valid chains as layered maps -/

namespace RowSystem

variable {S : ColumnarSpec} (R : RowSystem S) (k : ℕ)

/-- The layer action of `G = P × K` on `k` layers. -/
abbrev layerHom : S.P × S.K →* Equiv.Perm (Fin k) := (S.layerAct k).comp (MonoidHom.snd _ _)

/-- The valid chains of a spec are the maps from the layers to its valid
rows. -/
def chainsEquivLayered : R.chains k ≃ Layered (S.P × S.K) (layerHom k) R where
  toFun c := fun i => ⟨c.1.row i, c.2 i⟩
  invFun d := ⟨ColumnarSpec.Chain.mk fun i => (((show Fin k → R from d) i : S.Row) : Fin S.r → S.A),
    fun i => ((show Fin k → R from d) i).2⟩
  left_inv _ := Subtype.ext (ColumnarSpec.Chain.ext fun _ _ => rfl)
  right_inv _ := funext fun _ => rfl

theorem chainsEquivLayered_equivariant :
    IsEquivariant (G := S.P × S.K) (chainsEquivLayered R k) := by
  intro g c
  funext i
  apply Subtype.ext
  show (g • c.1).row i = g • c.1.row ((S.layerAct k g.2)⁻¹ i)
  exact ColumnarSpec.row_smul S g c.1 i

end RowSystem

/-- **Theorem D, row level ⇒ chain level**: two row systems of one spec
that are equivariantly equivalent have equivariantly equivalent chain
sets, for every number of layers. -/
theorem chainsEquiv_of_rowsEquiv {S : ColumnarSpec} {R R' : RowSystem S} {e : R ≃ R'}
    (he : IsEquivariant (G := S.P × S.K) e) (k : ℕ) :
    ∃ E : R.chains k ≃ R'.chains k, IsEquivariant (G := S.P × S.K) E := by
  refine ⟨(RowSystem.chainsEquivLayered R k).trans
    ((Layered.map e).trans (RowSystem.chainsEquivLayered R' k).symm), ?_⟩
  intro g c
  simp only [Equiv.trans_apply]
  rw [RowSystem.chainsEquivLayered_equivariant, Layered.map_equivariant he]
  apply (RowSystem.chainsEquivLayered R' k).injective
  rw [Equiv.apply_symm_apply, RowSystem.chainsEquivLayered_equivariant, Equiv.apply_symm_apply]

end ColumnarGSets.Alphabets
