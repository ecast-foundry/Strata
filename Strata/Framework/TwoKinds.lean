module

public import Strata.Framework.PolyaContent
public import Strata.Framework.Flip

/-!
# Two kinds of layers, counted by composition, on any flip spec

Stacks that mix two kinds of layers, each kind the orbit of one base row
(`bN`, unmarked; `bT`, marked) and no symmetry turning one kind into the
other, counted by the number of layers of the marked kind (ADR-0018,
phase 2). The spec is any flip spec (`ColumnarSpec.IsFlip`): every `g`
keeps the layers or reverses them, through `ε : G →* ℤ/2`. JAM and the
PbO-type cell are both.

By Pólya's theorem with content (`PowerSpec.content_poly`) on the rows view
(`RowSystem.toPower`),

  `|G| · N_n(X) = Σ_g hterm n (profileTwoKinds g)`

for every `n` (`card_mul_twoGen`), where the **two-kind profile** of `g`
(`profileTwoKinds`) is whether it keeps the layers, and the marked and unmarked
rows fixed by `g` and by `g²`, all computed on the group (`orbitFix`); and

  `hterm n (true,  a_T, a_N, _, _)    = (a_T X + a_N)ⁿ`,
  `hterm n (false, a_T, a_N, b_T, b_N) = (a_T X + a_N)^(n mod 2) (b_T X² + b_N)^⌊n/2⌋`.

The coefficient of `X^m` in `N_n` is the number of inequivalent `n`-layer
stacks with `m` marked layers (`coeff_twoGen`).

## Main definitions

- `rowsOf b`, `twoRows bN bT`: the rows of one kind, of both.
- `twoP bN bT n`: the stacks as a power action; `markT`: the marked rows.
- `profileTwoKinds bN bT ε`, `hterm n`: the two-kind profile and its term.
- `twoGen bN bT n`: the generating polynomial.

## Main results

- **`card_mul_twoGen`**, `card_mul_twoGen_eq` (through a multiset of
  profiles), `coeff_twoGen`.

## References

- [ADR-0018](../../docs/adr/0018-polya-de-bruijn-bridge.md).
-/

@[expose] public section

namespace Strata.Framework

open Function MulAction Polynomial

namespace ColumnarSpec

variable {S : ColumnarSpec} [Fintype S.G] [Fintype S.A] [DecidableEq S.A]

/-- The rows of one kind: the orbit of a base row. -/
abbrev rowsOf (b : S.Row) : RowSystem S :=
  RowSystem.generated (({b} : Finset S.Row) : Set _)

/-- The rows of the stacks: both kinds. -/
abbrev twoRows (bN bT : S.Row) : RowSystem S :=
  RowSystem.generated (({bN, bT} : Finset S.Row) : Set _)

section TwoKinds

variable (bN bT : S.Row)

omit [Fintype S.A] in
lemma mem_twoRows (w : S.Row) : w ∈ twoRows bN bT ↔ w ∈ rowsOf bN ∨ w ∈ rowsOf bT := by
  rw [mem_generated_singleton, mem_generated_singleton, RowSystem.mem_generated]
  constructor
  · rintro ⟨b, hb, g, rfl⟩
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hb
    · exact Or.inl ⟨g, rfl⟩
    · rw [Finset.mem_singleton.1 hb]
      exact Or.inr ⟨g, rfl⟩
  · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact ⟨bN, Finset.mem_coe.2 (Finset.mem_insert_self _ _), g, rfl⟩
    · exact ⟨bT, Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        g, rfl⟩

variable {bN bT}

omit [Fintype S.A] [DecidableEq S.A] in
lemma not_mem_of_ne (hne : ∀ x : S.G, x • bN ≠ bT) {w : S.Row} (hw : w ∈ rowsOf bN) :
    w ∉ rowsOf bT := by
  rw [mem_generated_singleton] at hw
  rw [mem_generated_singleton]
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hw
  apply hne (y⁻¹ * x)
  rw [mul_smul, ← hy, inv_smul_smul]

variable (bN bT) (n : ℕ)

/-- The two-kind stacks of `n` layers as colourings of the layers by rows. -/
abbrev twoP : PowerSpec := (twoRows bN bT).toPower n

/-- The marked colours: the rows of the kind `bT`. -/
def markT : Set (twoP bN bT n).C := {c | (show twoRows bN bT from c).1 ∈ rowsOf bT}

instance : DecidablePred (· ∈ markT bN bT n) := fun c =>
  inferInstanceAs (Decidable ((show twoRows bN bT from c).1 ∈ rowsOf bT))

omit [Fintype S.G] [Fintype S.A] in
lemma markT_invariant : PowerSpec.IsInvariant (markT bN bT n) := fun g c =>
  SubMulAction.smul_mem_iff' (rowsOf bT) (show S.G from g) (x := (show twoRows bN bT from c).1)

instance : Fintype (twoP bN bT n).G := inferInstanceAs (Fintype S.G)
instance : Fintype (twoP bN bT n).D := inferInstanceAs (Fintype (Fin n))
instance : DecidableEq (twoP bN bT n).D := inferInstanceAs (DecidableEq (Fin n))
instance : Fintype (twoP bN bT n).C := inferInstanceAs (Fintype (twoRows bN bT))
instance : DecidableEq (twoP bN bT n).C := inferInstanceAs (DecidableEq (twoRows bN bT))

lemma markedFix_eq (h : S.G) : PowerSpec.markedFix (markT bN bT n) h = orbitFix bT h := by
  rw [← fixRows_eq_orbitFix (rowsOf bT) bT (fun _ => mem_generated_singleton) h,
    ← natCard_fixRows]
  exact Nat.card_congr
    { toFun := fun c => ⟨⟨c.1.1, c.2.2⟩,
        Subtype.ext (show h • c.1.1 = c.1.1 from congrArg Subtype.val c.2.1)⟩
      invFun := fun w => ⟨⟨w.1.1, (mem_twoRows bN bT _).2 (Or.inr w.1.2)⟩,
        Subtype.ext (show h • w.1.1 = w.1.1 from congrArg Subtype.val w.2), w.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {bN bT}

lemma unmarkedFix_eq (hne : ∀ x : S.G, x • bN ≠ bT) (h : S.G) :
    PowerSpec.unmarkedFix (markT bN bT n) h = orbitFix bN h := by
  rw [← fixRows_eq_orbitFix (rowsOf bN) bN (fun _ => mem_generated_singleton) h,
    ← natCard_fixRows]
  exact Nat.card_congr
    { toFun := fun c => ⟨⟨c.1.1, ((mem_twoRows bN bT _).1 c.1.2).resolve_right c.2.2⟩,
        Subtype.ext (show h • c.1.1 = c.1.1 from congrArg Subtype.val c.2.1)⟩
      invFun := fun w => ⟨⟨w.1.1, (mem_twoRows bN bT _).2 (Or.inl w.1.2)⟩,
        Subtype.ext (show h • w.1.1 = w.1.1 from congrArg Subtype.val w.2),
        not_mem_of_ne hne w.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (ε : S.G →* Multiplicative (ZMod 2)) (bN bT)

/-- The two-kind profile of `g`: whether it keeps the layers, and the marked
and unmarked rows fixed by `g` and by `g²`. -/
def profileTwoKinds (g : S.G) : Bool × ℕ × ℕ × ℕ × ℕ :=
  (decide (ε g = 1), orbitFix bT g, orbitFix bN g, orbitFix bT (g * g), orbitFix bN (g * g))

/-- **Fixed rows of an orbit, from an explicit list of it**: when the list
`L` (without repetitions) is the orbit of `b`, `orbitFix b g` is the number
of its entries fixed by `g`. Much cheaper for the kernel than `orbitFix`,
which runs over the whole group. -/
lemma orbitFix_eq_list (b : S.Row) (L : List S.Row) (hL : L.Nodup)
    (h1 : ∀ x : S.G, x • b ∈ L) (h2 : ∀ w ∈ L, ∃ x : S.G, x • b = w) (g : S.G) :
    orbitFix b g = (L.filter fun w => decide (g • w = w)).length := by
  rw [← fixRows_eq_orbitFix (rowsOf b) b (fun _ => mem_generated_singleton) g, fixRows,
    ← List.toFinset_card_of_nodup (hL.filter _)]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, mem_generated_singleton]
  constructor
  · rintro ⟨⟨x, rfl⟩, hw⟩
    exact ⟨h1 x, hw⟩
  · rintro ⟨hw, hg⟩
    exact ⟨h2 w hw, hg⟩

/-- A list (without repetitions) that contains the orbit of `b` and has its
size is the orbit: every entry is reached. Saves the kernel an existential
over the group. -/
lemma reach_of_card (b : S.Row) (L : List S.Row) (hL : L.Nodup) (h1 : ∀ x : S.G, x • b ∈ L)
    (hc : orbitFix b 1 = L.length) : ∀ w ∈ L, ∃ x : S.G, x • b = w := by
  have hsub : Finset.univ.filter (· ∈ rowsOf b) ⊆ L.toFinset := by
    intro w hw
    obtain ⟨x, rfl⟩ := mem_generated_singleton.1 (Finset.mem_filter.1 hw).2
    exact List.mem_toFinset.2 (h1 x)
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [List.toFinset_card_of_nodup hL, card_generated_singleton, hc])
  intro w hw
  have hw' : w ∈ Finset.univ.filter (· ∈ rowsOf b) := heq ▸ List.mem_toFinset.2 hw
  exact mem_generated_singleton.1 (Finset.mem_filter.1 hw').2

/-- The two-kind profile from explicit lists of the two orbits. -/
def profileTwoKindsL (LN LT : List S.Row) (g : S.G) : Bool × ℕ × ℕ × ℕ × ℕ :=
  (decide (ε g = 1), (LT.filter fun w => decide (g • w = w)).length,
    (LN.filter fun w => decide (g • w = w)).length,
    (LT.filter fun w => decide ((g * g) • w = w)).length,
    (LN.filter fun w => decide ((g * g) • w = w)).length)

lemma profileTwoKinds_eq_list (LN LT : List S.Row) (hN : LN.Nodup) (hT : LT.Nodup)
    (hN1 : ∀ x : S.G, x • bN ∈ LN) (hN2 : ∀ w ∈ LN, ∃ x : S.G, x • bN = w)
    (hT1 : ∀ x : S.G, x • bT ∈ LT) (hT2 : ∀ w ∈ LT, ∃ x : S.G, x • bT = w) :
    profileTwoKinds bN bT ε = profileTwoKindsL ε LN LT := funext fun g => by
  simp only [profileTwoKinds, profileTwoKindsL, orbitFix_eq_list bN LN hN hN1 hN2,
    orbitFix_eq_list bT LT hT hT1 hT2]

/-- The contribution of `g` to the generating polynomial, from its profile. -/
noncomputable def hterm (x : Bool × ℕ × ℕ × ℕ × ℕ) : ℕ[X] :=
  if x.1 then ((x.2.1 : ℕ[X]) * X + (x.2.2.1 : ℕ[X])) ^ n
  else ((x.2.1 : ℕ[X]) * X + (x.2.2.1 : ℕ[X])) ^ (n % 2) *
    ((x.2.2.2.1 : ℕ[X]) * X ^ 2 + (x.2.2.2.2 : ℕ[X])) ^ (n / 2)

lemma prod_cycles_of_eq_one {M : Type*} [CommMonoid M] (F : ℕ → M) :
    ∀ τ : Equiv.Perm (Fin n), τ = 1 →
      ∏ O : Cycles τ, F (minimalPeriod τ (cycleRep τ O)) = F 1 ^ n := by
  rintro τ rfl
  exact prod_cycles_one n F

lemma prod_cycles_of_eq_rev {M : Type*} [CommMonoid M] (F : ℕ → M) :
    ∀ τ : Equiv.Perm (Fin n), τ = Fin.revPerm →
      ∏ O : Cycles τ, F (minimalPeriod τ (cycleRep τ O)) = F 1 ^ (n % 2) * F 2 ^ (n / 2) := by
  rintro τ rfl
  exact prod_cycles_rev n F

variable {ε bN bT}

/-- The product over the cycles of `g` is `hterm` of its profile. -/
lemma prod_cycles_eq_hterm (hε : S.IsFlip ε) (hne : ∀ x : S.G, x • bN ≠ bT) (g : S.G) :
    ∏ O : Cycles ((twoP bN bT n).dom g),
        ((PowerSpec.markedFix (markT bN bT n)
            (g ^ minimalPeriod ((twoP bN bT n).dom g) (cycleRep ((twoP bN bT n).dom g) O)) :
              ℕ[X]) *
          X ^ minimalPeriod ((twoP bN bT n).dom g) (cycleRep ((twoP bN bT n).dom g) O) +
        (PowerSpec.unmarkedFix (markT bN bT n)
            (g ^ minimalPeriod ((twoP bN bT n).dom g) (cycleRep ((twoP bN bT n).dom g) O)) :
              ℕ[X])) =
      hterm n (profileTwoKinds bN bT ε g) := by
  let F : ℕ → ℕ[X] := fun L =>
    (PowerSpec.markedFix (markT bN bT n) (g ^ L) : ℕ[X]) * X ^ L +
      (PowerSpec.unmarkedFix (markT bN bT n) (g ^ L) : ℕ[X])
  show ∏ O : Cycles ((twoP bN bT n).dom g), F (minimalPeriod _ (cycleRep _ O)) = _
  by_cases h : ε g = 1
  · refine (prod_cycles_of_eq_one n F ((twoP bN bT n).dom g) (hε.layerAct_of_eq_one h)).trans ?_
    simp only [F, hterm, profileTwoKinds, pow_one, markedFix_eq, unmarkedFix_eq n hne, h, decide_true,
      ite_true]
  · refine (prod_cycles_of_eq_rev n F ((twoP bN bT n).dom g) (hε.layerAct_of_ne_one h)).trans ?_
    simp only [F, hterm, profileTwoKinds, pow_one, sq, markedFix_eq, unmarkedFix_eq n hne, h,
      decide_false, Bool.false_eq_true, ite_false]

variable (bN bT)

/-- The orbits of the two-kind stacks, finitely many. -/
noncomputable instance : Fintype (Quotient (orbitRel (twoP bN bT n).G (twoP bN bT n).Fun)) :=
  Fintype.ofFinite _

/-- The generating polynomial `N_n`: the coefficient of `X^m` is the number
of inequivalent `n`-layer stacks with `m` layers of the marked kind. -/
noncomputable def twoGen : ℕ[X] :=
  ∑ Ω, (X : ℕ[X]) ^ PowerSpec.contentQ (markT_invariant bN bT n) Ω

lemma coeff_twoGen (m : ℕ) :
    (twoGen bN bT n).coeff m =
      Fintype.card {Ω : Quotient (orbitRel (twoP bN bT n).G (twoP bN bT n).Fun) //
        PowerSpec.contentQ (markT_invariant bN bT n) Ω = m} :=
  PowerSpec.coeff_content_poly (markT_invariant bN bT n) m

variable {bN bT}

/-- **The two-kind formula**: `|G| · N_n = Σ_g hterm n (profileTwoKinds g)`. -/
theorem card_mul_twoGen (hε : S.IsFlip ε) (hne : ∀ x : S.G, x • bN ≠ bT) :
    (Fintype.card S.G : ℕ[X]) * twoGen bN bT n = ∑ g : S.G, hterm n (profileTwoKinds bN bT ε g) := by
  rw [show (Fintype.card S.G : ℕ[X]) = (Fintype.card (twoP bN bT n).G : ℕ[X]) from rfl,
    twoGen, PowerSpec.content_poly (markT_invariant bN bT n)]
  exact Finset.sum_congr rfl fun g _ => prod_cycles_eq_hterm n hε hne g

/-- The two-kind formula through the multiset of profiles. -/
theorem card_mul_twoGen_eq (hε : S.IsFlip ε) (hne : ∀ x : S.G, x • bN ≠ bT)
    {p : Multiset (Bool × ℕ × ℕ × ℕ × ℕ)}
    (hp : (Finset.univ : Finset S.G).val.map (profileTwoKinds bN bT ε) = p) :
    (Fintype.card S.G : ℕ[X]) * twoGen bN bT n = (p.map (hterm n)).sum := by
  rw [card_mul_twoGen n hε hne, Finset.sum_eq_multiset_sum,
    show (fun g => hterm n (profileTwoKinds bN bT ε g)) = hterm n ∘ profileTwoKinds bN bT ε from rfl,
    ← Multiset.map_map, hp]

end TwoKinds

end ColumnarSpec

end Strata.Framework
