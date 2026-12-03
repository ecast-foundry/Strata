module

public import Strata.Framework.Flip
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Restrict: a columnar `G`-set seen by a subgroup

Restricting the group of a columnar spec to a subgroup `H ≤ G` gives
another columnar spec, with the same chains and rows, and the three
actions composed with the inclusion `H ↪ G`. Each criterion of
equivalence (with or without reflections, flips or changes of registry;
the symmetry left by a substrate) is a subgroup of the group of the
scaffold, so one spec with a large group yields all of them
(ADR-0017).

## Main definitions

- `ColumnarSpec.restrict S H`: the spec `S` with group `H`.
- `RowSystem.restrict R H`: the same valid rows, as a row system of
  `S.restrict H`.

## Main results

- `restrict_smul`: `H` acts on chains through the inclusion.
- `mem_restrict_chains`: the valid chains are the same.
- **`card_orbits_le_restrict`**: every `G`-orbit is a union of
  `H`-orbits, so there are at least as many `H`-orbits.
- `IsFlip.restrict`: a flip spec restricts to a flip spec.
- `fixRows_restrict`, `profile_restrict`: a subgroup fixes the same rows;
  the profile of the restriction is that of `S` on `H`.

## References

- [ADR-0017](../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Framework

namespace ColumnarSpec

variable (S : ColumnarSpec)

/-- **The restriction of `S` to a subgroup `H`**: same alphabet and sites,
group `H`, each action composed with the inclusion. -/
def restrict (H : Subgroup S.G) : ColumnarSpec where
  A := S.A
  r := S.r
  G := H
  siteAct := S.siteAct.comp H.subtype
  tokenAct := S.tokenAct.comp H.subtype
  layerAct k := (S.layerAct k).comp H.subtype

variable {S} {H : Subgroup S.G} {k : ℕ}

/-- The inclusion of the group of the restriction into `G`. -/
def restrictIncl (H : Subgroup S.G) : (S.restrict H).G →* S.G := H.subtype

instance [Fintype S.A] : Fintype (S.restrict H).A := inferInstanceAs (Fintype S.A)
instance [DecidableEq S.A] : DecidableEq (S.restrict H).A := inferInstanceAs (DecidableEq S.A)

/-- `H` acts on the chains through the inclusion `H ↪ G`. -/
lemma restrict_smul (h : (S.restrict H).G) (c : (S.restrict H).Chain k) :
    h • c = (show (S.restrict H).Chain k from
      (restrictIncl H h • (show S.Chain k from c))) :=
  rfl

/-- `H` acts on the rows through the inclusion `H ↪ G`. -/
lemma restrict_smul_row (h : (S.restrict H).G) (w : (S.restrict H).Row) :
    h • w = (show (S.restrict H).Row from (restrictIncl H h • (show S.Row from w))) :=
  rfl

end ColumnarSpec

namespace RowSystem

open ColumnarSpec

variable {S : ColumnarSpec} (R : RowSystem S) (H : Subgroup S.G)

/-- The valid rows of `S`, as a row system of the restriction to `H`. -/
def restrict : RowSystem (S.restrict H) where
  carrier := {w | (show S.Row from w) ∈ R}
  smul_mem' h _ hw := R.smul_mem (restrictIncl H h) hw

variable {R H}

lemma mem_restrict {w : (S.restrict H).Row} :
    w ∈ R.restrict H ↔ (show S.Row from w) ∈ R := Iff.rfl

/-- The valid chains of the restriction are the valid chains of `S`. -/
lemma mem_restrict_chains {k : ℕ} (c : (S.restrict H).Chain k) :
    c ∈ (R.restrict H).chains k ↔ (show S.Chain k from c) ∈ R.chains k := Iff.rfl

variable (R H)

/-- **A subgroup sees at least as many orbits**: every `G`-orbit of valid
chains is a union of `H`-orbits. -/
theorem card_orbits_le_restrict [Fintype S.A] (k : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel S.G (R.chains k))) ≤
      Nat.card (Quotient (MulAction.orbitRel (S.restrict H).G ((R.restrict H).chains k))) := by
  classical
  let f : Quotient (MulAction.orbitRel (S.restrict H).G ((R.restrict H).chains k)) →
      Quotient (MulAction.orbitRel S.G (R.chains k)) :=
    Quotient.map' (fun x => (⟨x.1, x.2⟩ : R.chains k)) (by
      rintro a b ⟨h, hh⟩
      exact ⟨restrictIncl H h, Subtype.ext (congrArg Subtype.val hh)⟩)
  refine Nat.card_le_card_of_surjective f ?_
  rintro ⟨x⟩
  exact ⟨Quotient.mk'' ⟨x.1, x.2⟩, rfl⟩

end RowSystem

namespace ColumnarSpec

variable {S : ColumnarSpec} {ε : S.G →* Multiplicative (ZMod 2)}

/-- **A flip spec restricts to a flip spec**, through `ε` restricted to `H`. -/
lemma IsFlip.restrict (hε : S.IsFlip ε) (H : Subgroup S.G) :
    (S.restrict H).IsFlip (ε.comp H.subtype) := fun k => by
  show (S.layerAct k).comp H.subtype = _
  rw [hε k, MonoidHom.comp_assoc]
  rfl

variable [Fintype S.A] [DecidableEq S.A] {H : Subgroup S.G} (R : RowSystem S)
  [DecidablePred (· ∈ R)]

instance : DecidablePred (· ∈ R.restrict H) := fun w =>
  inferInstanceAs (Decidable ((show S.Row from w) ∈ R))

/-- A subgroup fixes the same valid rows. -/
lemma fixRows_restrict (h : (S.restrict H).G) :
    fixRows (R.restrict H) h = fixRows R (restrictIncl H h) :=
  rfl

/-- **The profile of a restriction** is the profile of `S` at the elements
of `H`. -/
lemma profile_restrict [Fintype (S.restrict H).G] :
    (Finset.univ : Finset (S.restrict H).G).val.map (profile (ε.comp H.subtype) (R.restrict H)) =
      (Finset.univ : Finset (S.restrict H).G).val.map
        fun h => profile ε R (restrictIncl H h) :=
  rfl

end ColumnarSpec

end Strata.Framework
