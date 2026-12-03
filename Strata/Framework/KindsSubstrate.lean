module

public import Strata.Framework.Kinds

/-!
# Stacks of several kinds on a substrate, by composition

A stack on a substrate is a pair (substrate position, stack): the
substrate positions are the orbit of a row `s`, the group acts on both,
and only the stack is weighed (`subGen`). By weighted Burnside,

  `|G| · P_n = Σ_g s(g) · kterm n (profileKinds g)`        (`card_mul_subGen`),

with `s(g) = orbitFix s g` the substrate positions fixed by `g`: a pair is
fixed when both parts are. With the full group this is "registries
distinguished" (`Instances/PbO/Substrate.lean`: the pairs up to `G` are the
stacks up to the stabilizer of the substrate position); restricted to the
elements that keep `z` it is a substrate that cannot be turned over
(ADR-0018 phase 4).

## Main results

- **`card_mul_subGen`**, `card_mul_subGen_eq` (through a multiset of
  profiles), `coeff_subGen`.

## References

- [ADR-0018](../../docs/adr/0018-polya-de-bruijn-bridge.md),
  [ADR-0017](../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Framework

open Function MulAction

namespace ColumnarSpec

variable {S : ColumnarSpec} [Fintype S.G] [Fintype S.A] [DecidableEq S.A]
  {ι : Type*} [Fintype ι] (b : ι → S.Row) (s : S.Row) (n : ℕ)

/-- The pairs (substrate row, chain). -/
abbrev SubChain : Type _ := rowsOf s × (kP b n).Fun

instance : MulAction (kP b n).G (rowsOf s) := inferInstanceAs (MulAction S.G (rowsOf s))

noncomputable instance : Fintype (SubChain b s n) :=
  inferInstanceAs (Fintype (rowsOf s × ((kP b n).D → (kP b n).C)))

instance : DecidableEq (SubChain b s n) :=
  inferInstanceAs (DecidableEq (rowsOf s × ((kP b n).D → (kP b n).C)))

noncomputable instance :
    Fintype (Quotient (orbitRel (kP b n).G (SubChain b s n))) := Fintype.ofFinite _

variable {b}

/-- The weight of a pair: the monomial of the composition of the stack. -/
noncomputable def subW (p : SubChain b s n) : MvPolynomial ι ℕ :=
  PowerSpec.weight (fun c => (MvPolynomial.X (kind b n c) : MvPolynomial ι ℕ)) p.2

omit [Fintype S.A] in
lemma subW_smul (hb : Distinct b) (g : (kP b n).G) (p : SubChain b s n) : subW s n (g • p) = subW s n p :=
  PowerSpec.weight_smul (PowerSpec.kindW_invariant (kind_invariant n hb)) g p.2

/-- The weight of an orbit of pairs. -/
noncomputable def subWQ (hb : Distinct b) : Quotient (orbitRel (kP b n).G (SubChain b s n)) → MvPolynomial ι ℕ :=
  Quotient.lift (subW s n) fun p q h => by
    obtain ⟨g, rfl⟩ := h
    exact subW_smul s n hb g q

/-- The generating polynomial of the stacks on the substrate, by
composition. -/
noncomputable def subGen (hb : Distinct b) : MvPolynomial ι ℕ := ∑ Ω, subWQ s n hb Ω

/-- The coefficient of the monomial `m` is the number of orbits of pairs
whose stack has composition `m`. -/
lemma coeff_subGen (hb : Distinct b) (m : ι →₀ ℕ) :
    (subGen s n hb).coeff m =
      Nat.card {Ω : Quotient (orbitRel (kP b n).G (SubChain b s n)) //
        subWQ s n hb Ω = MvPolynomial.monomial m 1} := by
  classical
  rw [subGen, MvPolynomial.coeff_sum, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun Ω _ => ?_
  induction Ω using Quotient.inductionOn with
  | h p =>
    show (subW s n p).coeff m = if subW s n p = _ then 1 else 0
    rw [subW, PowerSpec.weight_kind, MvPolynomial.coeff_monomial]
    by_cases h : PowerSpec.contentK (kind b n) p.2 = m
    · simp [h]
    · have h' : MvPolynomial.monomial (PowerSpec.contentK (kind b n) p.2) (1 : ℕ) ≠
          MvPolynomial.monomial m 1 :=
        fun e => h ((MvPolynomial.monomial_left_injective one_ne_zero) e)
      simp [h, h']

variable {ε : S.G →* Multiplicative (ZMod 2)}

/-- The substrate positions fixed by `g`, counted on the group. -/
lemma card_fixed_sub (g : S.G) :
    (Finset.univ.filter fun y : rowsOf s => g • y = y).card = orbitFix s g := by
  rw [← fixRows_eq_orbitFix (rowsOf s) s (fun _ => mem_generated_singleton) g, ← natCard_fixRows,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Stacks on a substrate**: `|G| · P_n = Σ_g s(g) · kterm n (profileKinds g)`. -/
theorem card_mul_subGen (hb : Distinct b) (hε : S.IsFlip ε) :
    (Fintype.card S.G : MvPolynomial ι ℕ) * subGen s n hb =
      ∑ g : S.G, (orbitFix s g : MvPolynomial ι ℕ) * kterm n (profileKinds b ε g) := by
  classical
  rw [show (Fintype.card S.G : MvPolynomial ι ℕ) = (Fintype.card (kP b n).G : MvPolynomial ι ℕ)
    from rfl, ← nsmul_eq_mul, subGen, ← sum_fixed_weight (subWQ s n hb)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hfilter : Finset.univ.filter (fun p : SubChain b s n => g • p = p) =
      (Finset.univ.filter fun y : rowsOf s => g • y = y) ×ˢ
        (Finset.univ.filter fun f : (kP b n).Fun => g • f = f) := by
    ext p
    simp [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]
  rw [hfilter, Finset.sum_product]
  show ∑ y ∈ _, ∑ f ∈ _, PowerSpec.weight (P := kP b n)
    (fun c => (MvPolynomial.X (kind b n c) : MvPolynomial ι ℕ)) f = _
  rw [Finset.sum_const, nsmul_eq_mul]
  exact congrArg₂ (· * ·) (congrArg Nat.cast (card_fixed_sub s (show S.G from g)))
    ((PowerSpec.sum_fixed_weight_pow (PowerSpec.kindW_invariant (kind_invariant n hb)) g).trans
      (prod_cycles_eq_kterm n hε hb g))

/-- The formula through the multiset of profiles, with the substrate count. -/
theorem card_mul_subGen_eq (hb : Distinct b) (hε : S.IsFlip ε)
    {p : Multiset (ℕ × Bool × (ι → ℕ) × (ι → ℕ))}
    (hp : (Finset.univ : Finset S.G).val.map (fun g => (orbitFix s g, profileKinds b ε g)) = p) :
    (Fintype.card S.G : MvPolynomial ι ℕ) * subGen s n hb =
      (p.map fun x => (x.1 : MvPolynomial ι ℕ) * kterm n x.2).sum := by
  rw [card_mul_subGen s n hb hε, Finset.sum_eq_multiset_sum, ← hp, Multiset.map_map]
  rfl

end ColumnarSpec

end Strata.Framework
