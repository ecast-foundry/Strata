module

public import Strata.Framework.Spec
public import Strata.Framework.OrbitCount

/-!
# AlphabetMap: changing the alphabet of a columnar spec

A columnar spec can be given a new alphabet `B`, acted on by its group
through `β : G →* Perm B`, keeping the sites, the layers and the group
(`withAlphabet`). An injective map `f : A → B` that commutes with the two
actions on the tokens carries every row system `R` to a row system
`R.map f` with **the same number of orbits of valid chains** for every
number of layers (`card_orbits_map`): enlarging the alphabet (more
slots, more displacements, more species) does not change the count of a
row system that does not use the new tokens.

## Main definitions

- `ColumnarSpec.withAlphabet S B β`: the spec `S` over the alphabet `B`.
- `RowSystem.mapRow f w`, `RowSystem.map R f hf`: the image of a row and
  of a row system.

## Main results

- `mapRow_smul`: `f` commutes with the action on rows.
- **`card_orbits_map`**: `R` and `R.map f hf` have the same number of
  orbits of valid chains, if `f` is injective.

## References

- [ADR-0017](../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Framework

namespace ColumnarSpec

/-- **The spec `S` over a new alphabet** `B`, on which `G` acts through `β`;
the sites, the layers and the group are those of `S`. -/
def withAlphabet (S : ColumnarSpec) (B : Type) (β : S.G →* Equiv.Perm B) : ColumnarSpec where
  A := B
  r := S.r
  G := S.G
  siteAct := S.siteAct
  tokenAct := β
  layerAct := S.layerAct

end ColumnarSpec

namespace RowSystem

open ColumnarSpec

variable {S : ColumnarSpec} {B : Type} {β : S.G →* Equiv.Perm B} (f : S.A → B)

/-- The image of a row, token by token. -/
def mapRow (w : S.Row) : (S.withAlphabet B β).Row := fun j => f (w j)

/-- The image of a chain, token by token. -/
def mapChain {n : ℕ} (c : S.Chain n) : (S.withAlphabet B β).Chain n :=
  Chain.mk fun i j => f (c.rows i j)

variable {f}

/-- `f` commutes with the action on rows. -/
lemma mapRow_smul (hf : ∀ (g : S.G) a, f (S.tokenAct g a) = β g (f a)) (g : S.G) (w : S.Row) :
    mapRow (β := β) f (g • w) = (show (S.withAlphabet B β).G from g) • mapRow f w :=
  funext fun _ => hf _ _

/-- The image of a row system: the images of its valid rows. -/
def map (R : RowSystem S) (hf : ∀ (g : S.G) a, f (S.tokenAct g a) = β g (f a)) :
    RowSystem (S.withAlphabet B β) where
  carrier := {w' | ∃ w ∈ R, mapRow f w = w'}
  smul_mem' g := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(show S.G from g) • w, R.smul_mem _ hw, mapRow_smul hf g w⟩

/-- **Changing the alphabet along an injective map keeps the count**: for
every number of layers, `R` and its image have the same number of orbits
of valid chains. -/
theorem card_orbits_map (R : RowSystem S) (hf : ∀ (g : S.G) a, f (S.tokenAct g a) = β g (f a))
    (hinj : Function.Injective f) (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel S.G (R.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (S.withAlphabet B β).G ((R.map hf).chains n))) := by
  classical
  let φ : R.chains n → (R.map hf).chains n := fun c =>
    ⟨mapChain f c.1, fun i => ⟨c.1.row i, c.2 i, rfl⟩⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun c d h => Subtype.ext (Chain.ext fun i j => hinj ?_), fun c' => ?_⟩
    · exact congrArg (fun x => (x.1 : (S.withAlphabet B β).Chain n).rows i j) h
    · have h' : ∀ i, ∃ w ∈ R, mapRow f w = (c'.1 : (S.withAlphabet B β).Chain n).row i :=
        fun i => c'.2 i
      choose w hw hwc using h'
      refine ⟨⟨Chain.mk w, hw⟩, Subtype.ext (Chain.ext fun i j => ?_)⟩
      exact congrFun (hwc i) j
  exact card_orbits_eq_of_surjective (MonoidHom.id S.G) Function.surjective_id
    (Equiv.ofBijective φ hφ)
    (fun g c => Subtype.ext (Chain.ext fun _ _ => (hf _ _ :)))

end RowSystem

end Strata.Framework
