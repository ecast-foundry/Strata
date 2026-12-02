module

public import Strata.Framework.Polya
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# PolyaContent: counting orbits by content (ADR-0018, phase 2)

Pólya's theorem proper counts orbits of colourings by **content**: how
many positions get a colour of a given kind. Here the kinds are two: a
`G`-invariant set `T` of **marked** colours and its complement. The content
of a colouring `f` is the number of positions `d` with `f d ∈ T`; it is
constant on orbits, and the generating polynomial

  `Σ_{orbits Ω} X^content(Ω) ∈ ℕ[X]`

has as coefficient of `X^m` the number of orbits with `m` marked positions.

Two steps, each the weighted form of a phase-1 result:

1. **Weighted Burnside** (`sum_fixed_weight`, any finite action): for any
   function `F` of the orbit, `Σ_g Σ_{x ∈ Fix(g)} F(Gx) = |G| • Σ_Ω F(Ω)`.
   Mathlib's bijection `sigmaFixedByEquivOrbitsProdGroup` keeps the orbit
   of the point (by `rfl`), so the weights follow it.
2. **Weighted de Bruijn** (`sum_fixed_content`): a colouring fixed by `g`
   is constant up to `g` on each cycle `O` of `g`, so a marked choice on
   `O` contributes `X^|O|`:

     `Σ_{f ∈ Fix(g)} X^content(f) = ∏_O (a_T(g, O) · X^|O| + a_N(g, O))`,

   with `a_T`, `a_N` the marked and unmarked colours fixed by `g^|O|`.

## Main definitions

- `PowerSpec.IsInvariant T`: `G` maps marked colours to marked colours.
- `PowerSpec.content T f`, `PowerSpec.contentQ T hT Ω`.
- `PowerSpec.markedFix`, `PowerSpec.unmarkedFix`: `a_T`, `a_N`.

## Main results

- **`sum_fixed_weight`**: weighted Burnside.
- `card_marked_eq_sum_cycles`: the content of an intertwining map, by cycles.
- **`PowerSpec.sum_fixed_content`**: weighted de Bruijn.
- **`PowerSpec.content_poly`**: `|G| · Σ_Ω X^content(Ω) = Σ_g ∏_O (…)`.
- **`PowerSpec.coeff_content_poly`**: its coefficients count the orbits by
  content.

## References

- [ADR-0018](../../docs/adr/0018-polya-de-bruijn-bridge.md).
-/

@[expose] public section

namespace Strata.Framework

open Function Equiv MulAction Polynomial

/-! ## Weighted Burnside -/

section Weighted

variable {G X M : Type*} [Group G] [MulAction G X] [AddCommMonoid M]

/-- **Weighted Burnside**: summing a function of the orbit over the fixed
points of every `g` gives `|G|` times its sum over the orbits. -/
theorem sum_fixed_weight [Fintype G] [Fintype X] [DecidableEq X]
    [Fintype (Quotient (orbitRel G X))] (F : Quotient (orbitRel G X) → M) :
    ∑ g : G, ∑ x ∈ Finset.univ.filter (fun x : X => g • x = x),
        F (Quotient.mk (orbitRel G X) x) =
      Fintype.card G • ∑ Ω, F Ω := by
  classical
  let e := sigmaFixedByEquivOrbitsProdGroup G X
  have h1 : ∀ g : G, ∑ x ∈ Finset.univ.filter (fun x : X => g • x = x),
        F (Quotient.mk (orbitRel G X) x) =
      ∑ x : fixedBy X g, F (Quotient.mk (orbitRel G X) (x : X)) :=
    fun g => Finset.sum_subtype _ (fun x => by simp [mem_fixedBy]) _
  have h2 : ∑ p : (Σ g : G, fixedBy X g), F (Quotient.mk (orbitRel G X) (p.2 : X)) =
      ∑ q : Quotient (orbitRel G X) × G, F q.1 := by
    rw [← e.sum_comp fun q => F q.1]
    exact Fintype.sum_congr _ _ fun ⟨_, _⟩ => rfl
  rw [Finset.sum_congr rfl fun g _ => h1 g]
  rw [← Fintype.sum_sigma (fun p : (Σ g : G, fixedBy X g) =>
    F (Quotient.mk (orbitRel G X) (p.2 : X))), h2, Fintype.sum_prod_type, Finset.smul_sum]
  simp [Finset.sum_const, Finset.card_univ]

end Weighted

/-! ## Marked positions along the cycles -/

section Cycles

variable {ι Y : Type*} [Fintype ι] (τ : Perm ι) (φ : Y → Y) (T : Set Y)

/-- The points of a cycle: as many as its period. -/
lemma card_fiber_cycle (O : Cycles τ) :
    Nat.card {x // (Quotient.mk (Perm.SameCycle.setoid τ) x : Cycles τ) = O} =
      minimalPeriod τ (cycleRep τ O) := by
  rw [← card_sameCycle]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  constructor
  · rintro rfl
    exact sameCycle_cycleRep τ x
  · intro h
    exact (Quotient.sound h.symm).trans (Quotient.out_eq O)

lemma iterate_mem_iff (hφ : ∀ y, φ y ∈ T ↔ y ∈ T) (n : ℕ) (y : Y) :
    φ^[n] y ∈ T ↔ y ∈ T := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, ih, hφ]

/-- **Marked positions of an intertwining map, by cycles**: if `f ∘ τ = φ ∘ f`
and `φ` keeps `T`, then `f` is marked on a whole cycle or nowhere on it. -/
theorem card_marked_eq_sum_cycles [DecidablePred (· ∈ T)] (hφ : ∀ y, φ y ∈ T ↔ y ∈ T) (f : ι → Y)
    (hf : Semiconj f τ φ) :
    Fintype.card {d // f d ∈ T} =
      ∑ O : Cycles τ, if f (cycleRep τ O) ∈ T then minimalPeriod τ (cycleRep τ O) else 0 := by
  classical
  have key : ∀ d, f d ∈ T ↔ f (cycleRep τ (Quotient.mk _ d)) ∈ T := by
    intro d
    conv_lhs => rw [← iterate_cycleExp τ d, (hf.iterate_right _) (cycleRep τ _)]
    exact iterate_mem_iff φ T hφ _ _
  rw [Fintype.card_subtype, Finset.card_filter,
    ← Finset.sum_fiberwise Finset.univ (Quotient.mk (Perm.SameCycle.setoid τ))]
  refine Finset.sum_congr rfl fun O _ => ?_
  have hO : ∀ d ∈ Finset.univ.filter (fun d => Quotient.mk (Perm.SameCycle.setoid τ) d = O),
      (if f d ∈ T then 1 else 0) = if f (cycleRep τ O) ∈ T then 1 else 0 := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [← hd.2]
    exact if_congr (key d) rfl rfl
  rw [Finset.sum_congr rfl hO, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ.filter
      (fun d => Quotient.mk (Perm.SameCycle.setoid τ) d = O)).card =
        minimalPeriod τ (cycleRep τ O) := by
    rw [← card_fiber_cycle τ O, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  split_ifs <;> simp

/-- **Products over the cycles of an involution**: `a` cycles of length 1
(the fixed points) and `(|ι| − a) / 2` of length 2. -/
theorem prod_cycles_involution {M : Type*} [CommMonoid M] (hτ : τ * τ = 1) (F : ℕ → M) :
    ∏ O : Cycles τ, F (minimalPeriod τ (cycleRep τ O)) =
      F 1 ^ Nat.card {x // τ x = x} * F 2 ^ ((Nat.card ι - Nat.card {x // τ x = x}) / 2) := by
  classical
  have hper : ∀ x, minimalPeriod τ x = 1 ∨ minimalPeriod τ x = 2 := fun x => by
    have h2 : IsPeriodicPt τ 2 x := by
      show τ^[2] x = x
      rw [iterate_succ_apply, iterate_one, ← Perm.mul_apply, hτ, Perm.one_apply]
    exact (Nat.dvd_prime Nat.prime_two).1 h2.minimalPeriod_dvd
  have eA : {x // τ x = x} ≃ {O : Cycles τ // minimalPeriod τ (cycleRep τ O) = 1} :=
    { toFun := fun x => ⟨⟦x.1⟧, by
        rw [minimalPeriod_eq_one_iff_isFixedPt]
        exact ((sameCycle_cycleRep τ x.1).apply_eq_self_iff).2 x.2⟩
      invFun := fun O => ⟨cycleRep τ O.1, minimalPeriod_eq_one_iff_isFixedPt.1 O.2⟩
      left_inv := fun x => Subtype.ext
        ((sameCycle_cycleRep τ x.1).eq_of_left
          (((sameCycle_cycleRep τ x.1).apply_eq_self_iff).2 x.2))
      right_inv := fun O => Subtype.ext (Quotient.out_eq O.1) }
  have hA : ((Finset.univ : Finset (Cycles τ)).filter
      fun O => minimalPeriod τ (cycleRep τ O) = 1).card = Nat.card {x // τ x = x} := by
    rw [Nat.card_congr eA, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum := sum_minimalPeriod_cycles τ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun O => minimalPeriod τ (cycleRep τ O) = 1)] at hsum
  have hs1 : ∑ O ∈ (Finset.univ : Finset (Cycles τ)).filter
      (fun O => minimalPeriod τ (cycleRep τ O) = 1), minimalPeriod τ (cycleRep τ O) =
      ((Finset.univ : Finset (Cycles τ)).filter
        fun O => minimalPeriod τ (cycleRep τ O) = 1).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun O hO => (Finset.mem_filter.1 hO).2
  have hs2 : ∑ O ∈ (Finset.univ : Finset (Cycles τ)).filter
      (fun O => ¬ minimalPeriod τ (cycleRep τ O) = 1), minimalPeriod τ (cycleRep τ O) =
      2 * ((Finset.univ : Finset (Cycles τ)).filter
        fun O => ¬ minimalPeriod τ (cycleRep τ O) = 1).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun O hO => (hper _).resolve_left (Finset.mem_filter.1 hO).2
  rw [hs1, hs2, hA] at hsum
  have hB : ((Finset.univ : Finset (Cycles τ)).filter
      fun O => ¬ minimalPeriod τ (cycleRep τ O) = 1).card =
      (Nat.card ι - Nat.card {x // τ x = x}) / 2 := by omega
  have h1 : ∏ O ∈ (Finset.univ : Finset (Cycles τ)).filter
      (fun O => minimalPeriod τ (cycleRep τ O) = 1), F (minimalPeriod τ (cycleRep τ O)) =
      F 1 ^ ((Finset.univ : Finset (Cycles τ)).filter
        fun O => minimalPeriod τ (cycleRep τ O) = 1).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun O hO => by rw [(Finset.mem_filter.1 hO).2]
  have h2 : ∏ O ∈ (Finset.univ : Finset (Cycles τ)).filter
      (fun O => ¬ minimalPeriod τ (cycleRep τ O) = 1), F (minimalPeriod τ (cycleRep τ O)) =
      F 2 ^ ((Finset.univ : Finset (Cycles τ)).filter
        fun O => ¬ minimalPeriod τ (cycleRep τ O) = 1).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun O hO => by
      rw [(hper _).resolve_left (Finset.mem_filter.1 hO).2]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun O => minimalPeriod τ (cycleRep τ O) = 1), h1, h2, hA, hB]

end Cycles

/-! ## The two layer permutations of a stack: identity and reversal -/

section Layers

/-- `Fin.rev` fixes one point if `n` is odd, none if `n` is even. -/
theorem card_fixed_rev (n : ℕ) : Nat.card {x : Fin n // Fin.rev x = x} = n % 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have : IsEmpty {x : Fin (2 * m) // Fin.rev x = x} := ⟨fun ⟨x, hx⟩ => by
      have := congrArg Fin.val hx
      simp only [Fin.val_rev] at this
      omega⟩
    rw [Nat.card_of_isEmpty]
    omega
  · have : Unique {x : Fin (2 * m + 1) // Fin.rev x = x} :=
      { default := ⟨⟨m, by omega⟩, by ext; simp only [Fin.val_rev]; omega⟩
        uniq := fun ⟨x, hx⟩ => by
          have := congrArg Fin.val hx
          simp only [Fin.val_rev] at this
          ext
          show x.val = m
          omega }
    rw [Nat.card_unique]
    omega

/-- Over the cycles of the reversal of `n` layers: `n % 2` fixed layers and
`n / 2` pairs. -/
theorem prod_cycles_rev {M : Type*} [CommMonoid M] (n : ℕ) (F : ℕ → M) :
    ∏ O : Cycles (Fin.revPerm : Perm (Fin n)),
        F (minimalPeriod Fin.revPerm (cycleRep (Fin.revPerm : Perm (Fin n)) O)) =
      F 1 ^ (n % 2) * F 2 ^ (n / 2) := by
  rw [prod_cycles_involution _ (by ext i; simp)]
  have h := card_fixed_rev n
  simp only [Fin.revPerm_apply] at h ⊢
  rw [h, Nat.card_eq_fintype_card, Fintype.card_fin]
  congr 2
  omega

/-- Over the cycles of the identity on `n` layers: `n` fixed layers. -/
theorem prod_cycles_one {M : Type*} [CommMonoid M] (n : ℕ) (F : ℕ → M) :
    ∏ O : Cycles (1 : Perm (Fin n)),
        F (minimalPeriod (1 : Perm (Fin n)) (cycleRep (1 : Perm (Fin n)) O)) = F 1 ^ n := by
  rw [prod_cycles_of_period_eq (L := 1) _ (fun x => by
    rw [minimalPeriod_eq_one_iff_isFixedPt]; rfl), Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.div_one]

end Layers

/-! ## Content of a colouring -/

namespace PowerSpec

variable {P : PowerSpec}

/-- `G` keeps the marked colours. -/
def IsInvariant (T : Set P.C) : Prop := ∀ (g : P.G) c, P.col g c ∈ T ↔ c ∈ T

/-- The **content** of a colouring: its number of marked positions. -/
def content (T : Set P.C) [DecidablePred (· ∈ T)] [Fintype P.D] (f : P.Fun) : ℕ :=
  Fintype.card {d : P.D // (show P.D → P.C from f) d ∈ T}

variable {T : Set P.C} [DecidablePred (· ∈ T)]

lemma content_smul [Fintype P.D] (hT : IsInvariant T) (g : P.G) (f : P.Fun) :
    content T (g • f) = content T f :=
  Fintype.card_congr (((P.dom g)⁻¹ : Perm P.D).subtypeEquiv fun d => by
    show P.col g ((show P.D → P.C from f) ((P.dom g)⁻¹ d)) ∈ T ↔
      (show P.D → P.C from f) ((P.dom g)⁻¹ d) ∈ T
    rw [hT])

/-- The content of an orbit. -/
def contentQ [Fintype P.D] (hT : IsInvariant T) : Quotient (orbitRel P.G P.Fun) → ℕ :=
  Quotient.lift (content T) fun a b h => by
    obtain ⟨g, rfl⟩ := h
    exact content_smul hT g b

variable (T)

/-- `a_T`: the marked colours fixed by `h`. -/
noncomputable def markedFix (h : P.G) : ℕ := Nat.card {c : P.C // P.col h c = c ∧ c ∈ T}

/-- `a_N`: the unmarked colours fixed by `h`. -/
noncomputable def unmarkedFix (h : P.G) : ℕ := Nat.card {c : P.C // P.col h c = c ∧ c ∉ T}

variable {T}

instance [Fintype P.D] [DecidableEq P.D] [Fintype P.C] : Fintype P.Fun :=
  inferInstanceAs (Fintype (P.D → P.C))

instance [Fintype P.D] [DecidableEq P.C] : DecidableEq P.Fun :=
  inferInstanceAs (DecidableEq (P.D → P.C))

/-- One factor of the weighted formula: the colours fixed by `h`, a marked
one weighing `X^L`. -/
lemma sum_fixed_colour [Fintype P.C] [DecidableEq P.C] (h : P.G) (L : ℕ) :
    ∑ c : {c : P.C // P.col h c = c}, (if (c : P.C) ∈ T then (X : ℕ[X]) ^ L else 1) =
      (markedFix T h : ℕ[X]) * X ^ L + (unmarkedFix T h : ℕ[X]) := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  congr 3
  · rw [markedFix, ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun c : P.C => P.col h c = c) (· ∈ T)), Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [unmarkedFix, ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun c : P.C => P.col h c = c) (· ∉ T)), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Weighted de Bruijn**: the colourings fixed by `g`, each weighing
`X^content`, are a product over the cycles `O` of `g` on the domain: a
marked colour fixed by `g^|O|` contributes `X^|O|`, an unmarked one `1`. -/
theorem sum_fixed_content [Fintype P.D] [DecidableEq P.D] [Fintype P.C] [DecidableEq P.C]
    (hT : IsInvariant T) (g : P.G) :
    ∑ f ∈ Finset.univ.filter (fun f : P.Fun => g • f = f), (X : ℕ[X]) ^ content T f =
      ∏ O : Cycles (P.dom g),
        ((markedFix T (g ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O)) : ℕ[X]) *
            X ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O) +
          (unmarkedFix T (g ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O)) : ℕ[X])) := by
  classical
  set L : Cycles (P.dom g) → ℕ := fun O => minimalPeriod (P.dom g) (cycleRep (P.dom g) O)
  let E : {f : P.Fun // g • f = f} ≃
      ((O : Cycles (P.dom g)) → {c : P.C // (P.col g)^[L O] c = c}) :=
    (Equiv.subtypeEquivRight fun f => smul_eq_self_iff g f).trans
      (semiconjEquiv (P.dom g) (P.col g))
  have hw : ∀ f : {f : P.Fun // g • f = f}, (X : ℕ[X]) ^ content T f.1 =
      ∏ O, (if ((E f O : P.C)) ∈ T then (X : ℕ[X]) ^ L O else 1) := by
    intro f
    have hc := card_marked_eq_sum_cycles (P.dom g) (P.col g) T (hT g)
      (show P.D → P.C from f.1) ((smul_eq_self_iff g f.1).1 f.2)
    rw [content, hc, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun O _ => ?_
    show _ = if (show P.D → P.C from f.1) (cycleRep (P.dom g) O) ∈ T then _ else _
    split_ifs <;> rfl
  rw [Finset.sum_subtype (p := fun f : P.Fun => g • f = f) _
    (fun f => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ f)))
    (fun f : P.Fun => (X : ℕ[X]) ^ content T f)]
  rw [Fintype.sum_congr _ _ hw, ← E.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun O (c : {c : P.C // (P.col g)^[L O] c = c}) =>
    if (c : P.C) ∈ T then (X : ℕ[X]) ^ L O else 1)]
  refine Finset.prod_congr rfl fun O _ => ?_
  rw [← sum_fixed_colour (T := T) (g ^ L O) (L O)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun c => by rw [map_pow, Perm.coe_pow]) _ _
    fun _ => rfl

/-- **Pólya's theorem with content**: `|G|` times the generating polynomial
of the orbits by content is the sum over `g` of the products over the
cycles of `g`. -/
theorem content_poly [Fintype P.G] [Fintype P.D] [DecidableEq P.D] [Fintype P.C]
    [DecidableEq P.C] [Fintype (Quotient (orbitRel P.G P.Fun))] (hT : IsInvariant T) :
    (Fintype.card P.G : ℕ[X]) * ∑ Ω, (X : ℕ[X]) ^ contentQ hT Ω =
      ∑ g : P.G, ∏ O : Cycles (P.dom g),
        ((markedFix T (g ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O)) : ℕ[X]) *
            X ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O) +
          (unmarkedFix T (g ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O)) : ℕ[X])) := by
  rw [← nsmul_eq_mul, ← sum_fixed_weight (fun Ω => (X : ℕ[X]) ^ contentQ hT Ω)]
  exact Finset.sum_congr rfl fun g _ => sum_fixed_content hT g

/-- The coefficient of `X^m` in the generating polynomial is the number of
orbits with content `m`. -/
theorem coeff_content_poly [Fintype P.D] [Fintype (Quotient (orbitRel P.G P.Fun))]
    (hT : IsInvariant T) (m : ℕ) :
    (∑ Ω, (X : ℕ[X]) ^ contentQ hT Ω).coeff m =
      Fintype.card {Ω : Quotient (orbitRel P.G P.Fun) // contentQ hT Ω = m} := by
  classical
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, Fintype.card_subtype]
  simp [eq_comm]

end PowerSpec

end Strata.Framework
