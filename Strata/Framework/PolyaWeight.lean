module

public import Strata.Framework.PolyaContent
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Pólya's theorem with weights, and content in several kinds

Pólya's theorem in full (ADR-0018, phase 3): every colour `c` carries a
weight `w c` in a commutative semiring, kept by the group
(`IsWInvariant`), and a colouring `f` weighs `∏_d w (f d)` (`weight`).
Then

  `|G| · Σ_Ω W(Ω) = Σ_g ∏_{cycles O of g} Σ_{c fixed by g^|O|} w(c)^|O|`

(`polya_weight`). On a cycle of `g` a fixed colouring takes colours from
one `⟨g⟩`-orbit, of equal weight, so the cycle weighs `w(c)^|O|`
(`prod_weight_eq_prod_cycles`).

Content in **several kinds**: a `G`-invariant map `κ : C → ι` sorts the
colours into kinds, and the weight `w c = X_{κ c}` in `MvPolynomial ι ℕ`
makes `W(Ω)` the monomial of the **content** of `Ω`, the number of positions
of each kind (`contentK`). The coefficient of the monomial `s` is the number
of orbits with content `s` (`coeff_kinds_poly`), and each factor of the
formula is `Σ_i a_i(h) X_i^L`, `a_i(h)` the colours of kind `i` fixed by `h`
(`sum_fixed_kind`). Two kinds (`PolyaContent.lean`) is `ι = Bool`, up to
the variable names.

## Main results

- `prod_weight_eq_prod_cycles`: an intertwining map, weighed by cycles.
- **`PowerSpec.sum_fixed_weight_pow`** (de Bruijn with weights),
  **`PowerSpec.polya_weight`** (Pólya's theorem).
- `PowerSpec.contentK`, `weight_kind`, **`kinds_poly`**,
  **`coeff_kinds_poly`**, `sum_fixed_kind`.

## References

- [ADR-0018](../../docs/adr/0018-polya-de-bruijn-bridge.md).
- G. Pólya, "Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und
  chemische Verbindungen", Acta Math. 68 (1937).
-/

@[expose] public section

namespace Strata.Framework

open Function Equiv MulAction

/-! ## Weights along the cycles -/

section Cycles

variable {ι Y M : Type*} [Fintype ι] [CommMonoid M] (τ : Perm ι) (φ : Y → Y) (w : Y → M)

omit [CommMonoid M] in
lemma iterate_weight (hφ : ∀ y, w (φ y) = w y) (n : ℕ) (y : Y) : w (φ^[n] y) = w y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, ih, hφ]

/-- **An intertwining map, weighed by cycles**: if `f ∘ τ = φ ∘ f` and `φ`
keeps the weight, `f` has one weight on each cycle. -/
theorem prod_weight_eq_prod_cycles (hφ : ∀ y, w (φ y) = w y) (f : ι → Y)
    (hf : Semiconj f τ φ) :
    ∏ d, w (f d) = ∏ O : Cycles τ, w (f (cycleRep τ O)) ^ minimalPeriod τ (cycleRep τ O) := by
  classical
  have key : ∀ d, w (f d) = w (f (cycleRep τ (Quotient.mk _ d))) := by
    intro d
    conv_lhs => rw [← iterate_cycleExp τ d, (hf.iterate_right _) (cycleRep τ _)]
    exact iterate_weight φ w hφ _ _
  rw [← Finset.prod_fiberwise Finset.univ (Quotient.mk (Perm.SameCycle.setoid τ))]
  refine Finset.prod_congr rfl fun O _ => ?_
  have hO : ∀ d ∈ Finset.univ.filter (fun d => Quotient.mk (Perm.SameCycle.setoid τ) d = O),
      w (f d) = w (f (cycleRep τ O)) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [← hd.2]
    exact key d
  rw [Finset.prod_congr rfl hO, Finset.prod_const]
  congr 1
  rw [← card_fiber_cycle τ O, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Cycles

namespace PowerSpec

variable {P : PowerSpec} {R : Type*} [CommSemiring R]

/-! ## Pólya's theorem with weights -/

/-- `G` keeps the weight of the colours. -/
def IsWInvariant (w : P.C → R) : Prop := ∀ (g : P.G) c, w (P.col g c) = w c

/-- The weight of a colouring: the product of the weights of its colours. -/
def weight [Fintype P.D] (w : P.C → R) (f : P.Fun) : R :=
  ∏ d, w ((show P.D → P.C from f) d)

variable {w : P.C → R}

lemma weight_smul [Fintype P.D] (hw : IsWInvariant w) (g : P.G) (f : P.Fun) :
    weight w (g • f) = weight w f := by
  show ∏ d, w (P.col g ((show P.D → P.C from f) ((P.dom g)⁻¹ d))) = _
  rw [Finset.prod_congr rfl fun d _ => hw g _]
  exact Equiv.prod_comp ((P.dom g)⁻¹) fun d => w ((show P.D → P.C from f) d)

/-- The weight of an orbit. -/
def weightQ [Fintype P.D] (hw : IsWInvariant w) : Quotient (orbitRel P.G P.Fun) → R :=
  Quotient.lift (weight w) fun a b h => by
    obtain ⟨g, rfl⟩ := h
    exact weight_smul hw g b

/-- **De Bruijn with weights**: the colourings fixed by `g`, weighed, are a
product over the cycles `O` of `g`: each cycle takes a colour fixed by
`g^|O|`, weighing `w(c)^|O|`. -/
theorem sum_fixed_weight_pow [Fintype P.D] [DecidableEq P.D] [Fintype P.C] [DecidableEq P.C]
    (hw : IsWInvariant w) (g : P.G) :
    ∑ f ∈ Finset.univ.filter (fun f : P.Fun => g • f = f), weight w f =
      ∏ O : Cycles (P.dom g),
        ∑ c : {c : P.C // P.col (g ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O)) c = c},
          w c ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O) := by
  classical
  set L : Cycles (P.dom g) → ℕ := fun O => minimalPeriod (P.dom g) (cycleRep (P.dom g) O)
  let E : {f : P.Fun // g • f = f} ≃
      ((O : Cycles (P.dom g)) → {c : P.C // (P.col g)^[L O] c = c}) :=
    (Equiv.subtypeEquivRight fun f => smul_eq_self_iff g f).trans
      (semiconjEquiv (P.dom g) (P.col g))
  have hW : ∀ f : {f : P.Fun // g • f = f}, weight w f.1 = ∏ O, w (E f O : P.C) ^ L O :=
    fun f => prod_weight_eq_prod_cycles (P.dom g) (P.col g) w (hw g)
      (show P.D → P.C from f.1) ((smul_eq_self_iff g f.1).1 f.2)
  rw [Finset.sum_subtype (p := fun f : P.Fun => g • f = f) _
    (fun f => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ f))) (weight w)]
  rw [Fintype.sum_congr _ _ hW, ← E.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun O (c : {c : P.C // (P.col g)^[L O] c = c}) => w c ^ L O)]
  refine Finset.prod_congr rfl fun O _ => ?_
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun c => by rw [map_pow, Perm.coe_pow]) _ _
    fun _ => rfl

/-- **Pólya's theorem with weights**: `|G|` times the total weight of the
orbits is the sum over `g` of the products over the cycles of `g`. -/
theorem polya_weight [Fintype P.G] [Fintype P.D] [DecidableEq P.D] [Fintype P.C]
    [DecidableEq P.C] [Fintype (Quotient (orbitRel P.G P.Fun))] (hw : IsWInvariant w) :
    (Fintype.card P.G : R) * ∑ Ω, weightQ hw Ω =
      ∑ g : P.G, ∏ O : Cycles (P.dom g),
        ∑ c : {c : P.C // P.col (g ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O)) c = c},
          w c ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O) := by
  rw [← nsmul_eq_mul, ← sum_fixed_weight (fun Ω => weightQ hw Ω)]
  exact Finset.sum_congr rfl fun g _ => sum_fixed_weight_pow hw g

/-! ## Content in several kinds -/

variable {ι : Type*} {κ : P.C → ι}

/-- `G` keeps the kind of every colour. -/
def IsKindInvariant (κ : P.C → ι) : Prop := ∀ (g : P.G) c, κ (P.col g c) = κ c

/-- The **content** of a colouring: the number of positions of each kind. -/
noncomputable def contentK [Fintype P.D] (κ : P.C → ι) (f : P.Fun) : ι →₀ ℕ :=
  ∑ d, Finsupp.single (κ ((show P.D → P.C from f) d)) 1

lemma kindW_invariant (hκ : IsKindInvariant κ) :
    IsWInvariant (fun c => (MvPolynomial.X (κ c) : MvPolynomial ι ℕ)) := fun g c => by
  simp only [hκ g c]

/-- With the weight `X_{κ c}`, a colouring weighs the monomial of its
content. -/
lemma weight_kind [Fintype P.D] (f : P.Fun) :
    weight (fun c => (MvPolynomial.X (κ c) : MvPolynomial ι ℕ)) f =
      MvPolynomial.monomial (contentK κ f) 1 := by
  rw [weight, contentK, MvPolynomial.monomial_sum_one]
  rfl

/-- **Pólya's theorem with content in several kinds.** -/
theorem kinds_poly [Fintype P.G] [Fintype P.D] [DecidableEq P.D] [Fintype P.C]
    [DecidableEq P.C] [Fintype (Quotient (orbitRel P.G P.Fun))] (hκ : IsKindInvariant κ) :
    (Fintype.card P.G : MvPolynomial ι ℕ) * ∑ Ω, weightQ (kindW_invariant hκ) Ω =
      ∑ g : P.G, ∏ O : Cycles (P.dom g),
        ∑ c : {c : P.C // P.col (g ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O)) c = c},
          (MvPolynomial.X (κ c) : MvPolynomial ι ℕ) ^ minimalPeriod (P.dom g) (cycleRep (P.dom g) O) :=
  polya_weight (kindW_invariant hκ)

/-- The coefficient of the monomial `s` is the number of orbits with
content `s`. -/
theorem coeff_kinds_poly [Fintype P.D] [Fintype (Quotient (orbitRel P.G P.Fun))]
    (hκ : IsKindInvariant κ) (s : ι →₀ ℕ) :
    (∑ Ω, weightQ (kindW_invariant hκ) Ω).coeff s =
      Nat.card {Ω : Quotient (orbitRel P.G P.Fun) //
        weightQ (kindW_invariant hκ) Ω = MvPolynomial.monomial s 1} := by
  classical
  rw [MvPolynomial.coeff_sum, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun Ω _ => ?_
  induction Ω using Quotient.inductionOn with
  | h f =>
    show (weight (fun c => (MvPolynomial.X (κ c) : MvPolynomial ι ℕ)) f).coeff s =
      if weight (fun c => (MvPolynomial.X (κ c) : MvPolynomial ι ℕ)) f = _ then 1 else 0
    rw [weight_kind, MvPolynomial.coeff_monomial]
    by_cases h : contentK κ f = s
    · simp [h]
    · have h' : MvPolynomial.monomial (contentK κ f) (1 : ℕ) ≠ MvPolynomial.monomial s 1 :=
        fun e => h ((MvPolynomial.monomial_left_injective one_ne_zero) e)
      simp [h, h']

/-- One factor of the formula, by kinds: the colours fixed by `h`, each
`X_{κ c}^L`, are `Σ_i a_i(h) X_i^L`. -/
lemma sum_fixed_kind [Fintype ι] [Fintype P.C] [DecidableEq P.C] (h : P.G) (L : ℕ) :
    ∑ c : {c : P.C // P.col h c = c}, (MvPolynomial.X (κ c) : MvPolynomial ι ℕ) ^ L =
      ∑ i, (Nat.card {c : P.C // P.col h c = c ∧ κ c = i} : MvPolynomial ι ℕ) *
        MvPolynomial.X i ^ L := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun c : {c : P.C // P.col h c = c} => κ c)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2], Finset.sum_const,
    nsmul_eq_mul]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext c
  simp [and_comm]

end PowerSpec

end Strata.Framework
