module

public import Strata.Framework.FixedPoints
public import Strata.Framework.OrbitCount

/-!
# Polya: the power action, de Bruijn's counting, and the bridge from chains

A group `G` acting on a finite **domain** `D` (positions) and on a set of
**colours** `C` acts on the colourings `f : D → C` by

  `(g • f)(d) = g · f(g⁻¹ · d)`,

the power action of de Bruijn's enumeration (the action behind Pólya
counting). A colouring is fixed by `g` iff it intertwines the two actions
of `g`, so it is a free choice, on each cycle `O` of `g` on `D`, of a
colour fixed by `g^|O|` (`card_semiconj`).

The chains of a columnar spec are colourings in two ways (ADR-0018):

- **cells view**: the domain is `Fin n × Fin r` (layers × sites), the
  colours are the tokens; `G` acts on the domain by `layerAct n × siteAct`
  and on the colours by `tokenAct` (`ColumnarSpec.toPower`);
- **rows view**: the domain is `Fin n` (layers), the colours are the valid
  rows of a row system (`RowSystem.toPower`).

Both are equivariant bijections, so every orbit count of Strata is a count
of power-action orbits; the rows view is the route of the Closed-Form
Theorems, and `burnside_cycles` is de Bruijn's formula applied to it.

## Main definitions

- `PowerSpec`: a group, a domain, colours, and two homomorphisms.
- `PowerSpec.Fun P`: the colourings `P.D → P.C`, with the power action.
- `ColumnarSpec.cellAct`, `ColumnarSpec.toPower`, `ColumnarSpec.powerEquiv`.
- `RowSystem.toPower`, `RowSystem.powerEquiv`.

## Main results

- `PowerSpec.smul_eq_self_iff`: fixed colourings intertwine the actions.
- **`PowerSpec.card_fixed`** (de Bruijn): `|Fix(g)| = ∏_O #{c | g^|O| • c = c}`.
- **`PowerSpec.card_fixed_of_col_eq_one`** (Pólya): with `g` fixing every
  colour, `|Fix(g)| = |C| ^ #cycles`.
- **`PowerSpec.burnside`**: `|C^D / G| · |G| = Σ_g ∏_O #{c | g^|O| • c = c}`.
- **`ColumnarSpec.card_orbits_toPower`**, **`RowSystem.card_orbits_toPower`**:
  chains and colourings have the same orbits.
- **`RowSystem.burnside_cycles_via_power`**: `burnside_cycles`, re-derived
  from `PowerSpec.burnside` through the rows view.

## References

- [ADR-0018](../../docs/adr/0018-polya-de-bruijn-bridge.md).
- N. G. de Bruijn, "Pólya's theory of counting" (1964).
-/

@[expose] public section

namespace Strata.Framework

open Function Equiv MulAction

/-- A **power action**: a group `G` acting on a domain `D` and on colours
`C`, through homomorphisms (as in `ColumnarSpec`, ADR-0015). -/
structure PowerSpec where
  /-- The group. -/
  G : Type
  [instGroup : Group G]
  /-- The domain (positions). -/
  D : Type
  /-- The colours. -/
  C : Type
  /-- The action on the domain. -/
  dom : G →* Perm D
  /-- The action on the colours. -/
  col : G →* Perm C

attribute [instance] PowerSpec.instGroup

namespace PowerSpec

variable (P : PowerSpec)

/-- The colourings `D → C`. A type synonym, so that the power action does
not clash with Mathlib's pointwise action on functions. -/
def Fun : Type := P.D → P.C

instance [Finite P.D] [Finite P.C] : Finite P.Fun := inferInstanceAs (Finite (P.D → P.C))

/-- **The power action**: `(g • f) d = col g (f ((dom g)⁻¹ d))`. -/
instance instMulActionFun : MulAction P.G P.Fun where
  smul g f := fun d => P.col g (f ((P.dom g)⁻¹ d))
  one_smul f := by
    funext d
    show P.col 1 (f ((P.dom 1)⁻¹ d)) = f d
    simp
  mul_smul g h f := by
    funext d
    show P.col (g * h) (f ((P.dom (g * h))⁻¹ d))
      = P.col g (P.col h (f ((P.dom h)⁻¹ ((P.dom g)⁻¹ d))))
    simp [Perm.mul_apply]

variable {P}

lemma smul_apply (g : P.G) (f : P.Fun) (d : P.D) :
    (g • f : P.D → P.C) d = P.col g (f ((P.dom g)⁻¹ d)) :=
  rfl

/-- A colouring is fixed by `g` iff it intertwines `dom g` with `col g`. -/
lemma smul_eq_self_iff (g : P.G) (f : P.Fun) :
    g • f = f ↔ Semiconj (f : P.D → P.C) (P.dom g) (P.col g) := by
  constructor
  · intro h d
    have := congrFun h (P.dom g d)
    simp only [smul_apply, Perm.inv_def, symm_apply_apply] at this
    exact this.symm
  · intro h
    funext d
    have := h ((P.dom g)⁻¹ d)
    simp only [Perm.inv_def, apply_symm_apply] at this
    simp only [smul_apply, Perm.inv_def]
    exact this.symm

/-- **de Bruijn's fixed-point formula**: the colourings fixed by `g` are
counted by the cycles `O` of `g` on the domain, each contributing the
colours fixed by `g ^ |O|`. -/
theorem card_fixed [Finite P.D] (g : P.G) :
    Nat.card {f : P.Fun // g • f = f} =
      ∏ O : Cycles (P.dom g),
        Nat.card {c : P.C // P.col (g ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O)) c = c} := by
  have e : {f : P.Fun // g • f = f} ≃ {f : P.D → P.C // Semiconj f (P.dom g) (P.col g)} :=
    Equiv.subtypeEquivRight fun f => smul_eq_self_iff g f
  rw [Nat.card_congr e, card_semiconj]
  refine Finset.prod_congr rfl fun O _ => ?_
  rw [map_pow, Perm.coe_pow]

/-- **Pólya's count**: if `g` fixes every colour, a fixed colouring is
constant on each cycle of `g`, so there are `|C| ^ #cycles`. -/
theorem card_fixed_of_col_eq_one [Finite P.D] (g : P.G) (hg : P.col g = 1) :
    Nat.card {f : P.Fun // g • f = f} = Nat.card P.C ^ Nat.card (Cycles (P.dom g)) := by
  rw [card_fixed, Nat.card_eq_fintype_card (α := Cycles (P.dom g)), ← Finset.card_univ,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun O _ => ?_
  rw [map_pow, hg, one_pow]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)

/-- **Burnside's lemma for a power action**, with de Bruijn's formula. -/
theorem burnside [Fintype P.G] [Finite P.D] [Finite P.C] :
    Nat.card (Quotient (orbitRel P.G P.Fun)) * Nat.card P.G =
      ∑ g : P.G, ∏ O : Cycles (P.dom g),
        Nat.card {c : P.C // P.col (g ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O)) c = c} := by
  classical
  let _ : Fintype P.Fun := Fintype.ofFinite _
  let _ : Fintype (Quotient (orbitRel P.G P.Fun)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← sum_card_fixedBy_eq_card_orbits_mul_card_group]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← card_fixed g, ← Nat.card_eq_fintype_card]
  rfl

end PowerSpec

/-! ## The cells view: chains as colourings of layers × sites -/

namespace ColumnarSpec

variable (S : ColumnarSpec) (n : ℕ)

/-- The action of `G` on the cells `(layer, site)`: `layerAct n × siteAct`. -/
def cellAct : S.G →* Perm (Fin n × Fin S.r) where
  toFun g := Equiv.prodCongr (S.layerAct n g) (S.siteAct g)
  map_one' := by ext ⟨i, j⟩ <;> simp
  map_mul' g h := by ext ⟨i, j⟩ <;> simp [Perm.mul_apply]

/-- The chains of `S` as a power action: cells coloured by tokens. -/
def toPower : PowerSpec where
  G := S.G
  D := Fin n × Fin S.r
  C := S.A
  dom := S.cellAct n
  col := S.tokenAct

/-- `S.G` acts on the colourings of the cells (it is `(S.toPower n).G`). -/
instance : MulAction S.G (S.toPower n).Fun :=
  inferInstanceAs (MulAction (S.toPower n).G (S.toPower n).Fun)

variable {S n}

/-- A chain is the colouring of its cells. -/
def powerEquiv : S.Chain n ≃ (S.toPower n).Fun where
  toFun c := fun p => c.rows p.1 p.2
  invFun f := Chain.mk fun i j => (f : Fin n × Fin S.r → S.A) (i, j)
  left_inv _ := Chain.ext fun _ _ => rfl
  right_inv _ := funext fun ⟨_, _⟩ => rfl

lemma powerEquiv_smul (g : S.G) (c : S.Chain n) :
    powerEquiv (g • c) = g • powerEquiv c :=
  funext fun ⟨_, _⟩ => rfl

/-- **The chains of a spec and the colourings of its cells have the same
orbits.** -/
theorem card_orbits_toPower :
    Nat.card (Quotient (orbitRel S.G (S.Chain n))) =
      Nat.card (Quotient (orbitRel S.G (S.toPower n).Fun)) :=
  card_orbits_eq_of_surjective (MonoidHom.id S.G) Function.surjective_id powerEquiv
    powerEquiv_smul

end ColumnarSpec

/-! ## The rows view: valid chains as colourings of the layers by rows -/

namespace RowSystem

variable {S : ColumnarSpec} (R : RowSystem S) (n : ℕ)

/-- The valid chains as a power action: layers coloured by valid rows. -/
def toPower : PowerSpec where
  G := S.G
  D := Fin n
  C := R
  dom := S.layerAct n
  col := toPermHom S.G R

/-- `S.G` acts on the colourings of the layers (it is `(R.toPower n).G`). -/
instance : MulAction S.G (R.toPower n).Fun :=
  inferInstanceAs (MulAction (R.toPower n).G (R.toPower n).Fun)

variable {R n}

/-- A valid chain is the colouring of its layers by its rows. -/
def powerEquiv : R.chains n ≃ (R.toPower n).Fun where
  toFun c := fun i => (⟨c.1.row i, c.2 i⟩ : R)
  invFun f := ⟨ColumnarSpec.Chain.mk fun i => ((show Fin n → R from f) i).1,
    fun i => ((show Fin n → R from f) i).2⟩
  left_inv _ := Subtype.ext (ColumnarSpec.Chain.ext fun _ _ => rfl)
  right_inv _ := funext fun _ => rfl

lemma powerEquiv_smul (g : S.G) (c : R.chains n) :
    powerEquiv (g • c) = g • powerEquiv c :=
  funext fun _ => rfl

/-- **The valid chains and the colourings of the layers by valid rows have
the same orbits.** -/
theorem card_orbits_toPower :
    Nat.card (Quotient (orbitRel S.G (R.chains n))) =
      Nat.card (Quotient (orbitRel S.G (R.toPower n).Fun)) :=
  card_orbits_eq_of_surjective (MonoidHom.id S.G) Function.surjective_id powerEquiv
    powerEquiv_smul

/-- **`burnside_cycles` is de Bruijn's formula on the rows view.** -/
theorem burnside_cycles_via_power [Finite S.A] [Fintype S.G] :
    Nat.card (Quotient (orbitRel S.G (R.chains n))) * Nat.card S.G =
      ∑ g : S.G, ∏ O : Cycles (S.layerAct n g),
        Nat.card {w : R // (g ^ minimalPeriod (S.layerAct n g)
          (cycleRep (S.layerAct n g) O)) • w = w} := by
  classical
  have : Fintype S.A := Fintype.ofFinite _
  have : Finite (R.toPower n).C := inferInstanceAs (Finite R)
  let : Fintype (R.toPower n).G := inferInstanceAs (Fintype S.G)
  have : Finite (R.toPower n).D := inferInstanceAs (Finite (Fin n))
  rw [card_orbits_toPower]
  exact PowerSpec.burnside (P := R.toPower n)

end RowSystem

end Strata.Framework
