module

public import ColumnarGSets.Framework.FixedPoints
public import ColumnarGSets.Framework.Involution
public import Mathlib.Data.Fin.Rev
public import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Flip specs: stacks whose layer group reverses the stacking order

A large family of layered materials has the same layer group: `K = ℤ/2`,
whose generator `v` reverses the order of the layers and acts on the atoms
by a *vertical reflection* (trivial for planar layers, `+ ↔ −` for buckled
ones). Only the site group `P`, the number of sites `r` and the alphabet
change from one material to another.

A `FlipSpec` packages exactly that data, and every counting result proved
for JAM holds for it: fixed chains, Burnside, profiles. JAM (`P = S₃`,
`r = 3`) and the square cell (`P = D₄`, `r = 4`) are two instances. New
vertical bucklings are new alphabets with their reflection (for instance
from a slot model with several heights).

## Main definitions

- `FlipSpec`: `P` acting on `Fin r`, an alphabet `A` with an involution `σ`
  (the vertical reflection).
- `FlipSpec.toSpec`: the columnar spec, with `K = ℤ/2`, `v ↦ σ` on atoms and
  `v ↦ reversal` on the layers.
- `fixRows`, `fixCount`, `profile`, `fixOfProfile`.

## Main results

- `card_fixed_flip`: `|Fix(g)| = aⁿ` (`g` keeps the layers) or
  `b^(n/2) · a^(n%2)` (`g` reverses them), `a`, `b` = valid rows fixed by
  `g`, `g²`.
- **`burnside_flip`**: `|X_n / G| · |G| = Σ_g fixCount n g`.
- **`burnside_profile`**: the same sum, as a function of the profile: the
  orbit count of every `n` is determined by `|G|` finite triples.

## References

- Paper §3 (`subsec:further-instances`), §5 (Burnside, `lem:fixed`).
- `Instances/JAM/Enumeration.lean` (the JAM case, proved first).
-/

@[expose] public section

namespace ColumnarGSets.Framework

/-- `v` reverses the stacking order. -/
def flipLayers (k : ℕ) : Multiplicative (ZMod 2) →* Equiv.Perm (Fin k) :=
  involutionHom Fin.revPerm (by ext i; simp)

lemma flipLayers_v {k : ℕ} : flipLayers k Z2.v = Fin.revPerm := by simp [flipLayers]

/-- **A flip spec**: sites acted on by `P`, and an alphabet with its vertical
reflection; the layer group is `ℤ/2`, reversing the stack. -/
structure FlipSpec where
  /-- The alphabet. -/
  A : Type
  /-- The number of sites. -/
  r : ℕ
  /-- The site group. -/
  P : Type
  [instGroupP : Group P]
  /-- The action of `P` on the sites. -/
  colAct : P →* Equiv.Perm (Fin r)
  /-- The vertical reflection of the atoms (`1` for planar layers). -/
  σ : Equiv.Perm A
  /-- The reflection is an involution. -/
  hσ : σ * σ = 1

attribute [instance] FlipSpec.instGroupP

namespace FlipSpec

variable (F : FlipSpec)

/-- The columnar spec of a flip spec. -/
def toSpec : ColumnarSpec where
  A := F.A
  r := F.r
  P := F.P
  K := Multiplicative (ZMod 2)
  colAct := F.colAct
  atomAct := involutionHom F.σ F.hσ
  layerAct := flipLayers

/-- The symmetry group `G = P × ℤ/2`. -/
abbrev G : Type := F.toSpec.P × F.toSpec.K

instance [Fintype F.A] : Fintype F.toSpec.A := inferInstanceAs (Fintype F.A)
instance [DecidableEq F.A] : DecidableEq F.toSpec.A := inferInstanceAs (DecidableEq F.A)
instance [Fintype F.P] : Fintype F.toSpec.P := inferInstanceAs (Fintype F.P)
instance [DecidableEq F.P] : DecidableEq F.toSpec.P := inferInstanceAs (DecidableEq F.P)
instance : Fintype F.toSpec.K := (Multiplicative.fintype : Fintype (Multiplicative (ZMod 2)))
instance : DecidableEq F.toSpec.K := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

lemma layerAct_of_eq_one {n : ℕ} {t : F.toSpec.K} (h : t = 1) : F.toSpec.layerAct n t = 1 := by
  rw [h]; exact map_one _

lemma layerAct_of_eq_v {n : ℕ} {t : F.toSpec.K} (h : t = Z2.v) :
    F.toSpec.layerAct n t = Fin.revPerm := by
  rw [h]; exact flipLayers_v

lemma card_G [Fintype F.P] : Nat.card F.G = 2 * Nat.card F.P := by
  rw [Nat.card_prod, mul_comm]
  congr 1
  change Nat.card (Multiplicative (ZMod 2)) = 2
  rw [Nat.card_eq_fintype_card]
  rfl

/-! ## Counting -/

variable [Fintype F.A] [DecidableEq F.A] (R : RowSystem F.toSpec) [DecidablePred (· ∈ R)]

/-- The number of valid rows fixed by `g`. -/
def fixRows (g : F.G) : ℕ :=
  (Finset.univ.filter fun w : F.toSpec.Row => w ∈ R ∧ g • w = w).card

lemma natCard_fixRows (g : F.G) : Nat.card {w : R // g • w = w} = F.fixRows R g := by
  rw [fixRows, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun w => ⟨w.1.1, w.1.2, congrArg Subtype.val w.2⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, Subtype.ext w.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `|Fix(g)|` on valid `n`-layer chains. -/
def fixCount (n : ℕ) (g : F.G) : ℕ :=
  if g.2 = 1 then F.fixRows R g ^ n else F.fixRows R (g * g) ^ (n / 2) * F.fixRows R g ^ (n % 2)

/-- **Fixed chains**: `aⁿ` or `b^(n/2) · a^(n%2)`. -/
theorem card_fixed_flip (n : ℕ) (g : F.G) :
    Nat.card {c : F.toSpec.Chain n // c ∈ R.chains n ∧ g • c = c} = F.fixCount R n g := by
  rw [RowSystem.card_fixed_chains_eq_semiconj]
  obtain ⟨p, t⟩ := g
  rcases Z2.eq_one_or_eq_v t with h | h
  · rw [F.layerAct_of_eq_one h, card_semiconj_one, Nat.card_eq_fintype_card (α := Fin n),
      Fintype.card_fin, natCard_fixRows, fixCount]
    dsimp only
    split_ifs
    · rfl
    · contradiction
  · have hne : ¬ t = 1 := fun e =>
      (by decide : ¬ (Z2.v : Multiplicative (ZMod 2)) = 1) (h ▸ e)
    rw [F.layerAct_of_eq_v h, card_semiconj_rev]
    simp only [smul_smul]
    rw [natCard_fixRows, natCard_fixRows, fixCount]
    dsimp only
    simp only [hne, ite_false]

/-- Fixed chains, as a cardinal on the subtype of valid chains. -/
lemma natCard_fixed_chains (n : ℕ) (g : F.G) :
    Nat.card {x : R.chains n // g • x = x} = F.fixCount R n g :=
  (RowSystem.natCard_fixed_subtype R g).trans (F.card_fixed_flip R n g)

/-- **Burnside for any flip spec**: `|X_n / G| · |G| = Σ_g fixCount n g`. -/
theorem burnside_flip [Fintype F.P] (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel F.G (R.chains n))) * (2 * Nat.card F.P) =
      ∑ g : F.G, F.fixCount R n g := by
  rw [← card_G, RowSystem.burnside_fixed]
  exact Finset.sum_congr rfl fun g _ => F.card_fixed_flip R n g

/-- The profile of `g`: whether it keeps the layer order, and the numbers of
valid rows fixed by `g` and by `g²`. -/
def profile (g : F.G) : Bool × ℕ × ℕ :=
  (decide (g.2 = 1), F.fixRows R g, F.fixRows R (g * g))

/-- `|Fix|` as a function of the profile. -/
def fixOfProfile (n : ℕ) (x : Bool × ℕ × ℕ) : ℕ :=
  if x.1 then x.2.1 ^ n else x.2.2 ^ (n / 2) * x.2.1 ^ (n % 2)

/-- **Burnside through the profile**: the orbit count of every `n` is
determined by the `|G|` triples of the profile. -/
theorem burnside_profile [Fintype F.P] (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel F.G (R.chains n))) * (2 * Nat.card F.P) =
      (((Finset.univ : Finset F.G).val.map (F.profile R)).map (fixOfProfile n)).sum := by
  rw [burnside_flip, Multiset.map_map]
  refine (Finset.sum_eq_multiset_sum _ _).trans (congrArg _ (Multiset.map_congr rfl fun g _ => ?_))
  by_cases h : g.2 = 1 <;> simp [fixCount, fixOfProfile, profile, h]

end FlipSpec

end ColumnarGSets.Framework
