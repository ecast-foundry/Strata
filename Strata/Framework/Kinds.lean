module

public import Strata.Framework.PolyaWeight
public import Strata.Framework.TwoKinds

/-!
# Several kinds of layers, counted by composition, on any flip spec

Stacks that mix layers of kinds `i : ι`, each kind the orbit of a base row
`b i`, no symmetry turning one kind into another (`Distinct b`), counted
by their **composition**: how many layers of each kind (ADR-0018, phase 3).
The generating polynomial lives in `MvPolynomial ι ℕ`, one variable `X_i`
per kind (`kGen`); the coefficient of the monomial `∏ X_i^{s_i}` is the
number of inequivalent stacks with `s_i` layers of kind `i`
(`coeff_kGen`).

On a flip spec (`IsFlip ε`), Pólya's theorem with weights
(`PowerSpec.kinds_poly`) gives

  `|G| · P_n = Σ_g kterm n (profileKinds g)`        (`card_mul_kGen`),

`kterm n (true, a, _)  = (Σ_i a_i X_i)ⁿ`,
`kterm n (false, a, b) = (Σ_i a_i X_i)^(n mod 2) · (Σ_i b_i X_i²)^⌊n/2⌋`,

where the **profile** of `g` (`profileKinds`) is whether it keeps the layers
and the rows of each kind fixed by `g` (`a`) and by `g²` (`b`), computed on
the group (`orbitFix`). Two kinds is `Framework/TwoKinds.lean`.

## References

- [ADR-0018](../../docs/adr/0018-polya-de-bruijn-bridge.md).
-/

@[expose] public section

namespace Strata.Framework

open Function MulAction

namespace ColumnarSpec

variable {S : ColumnarSpec} [Fintype S.G] [Fintype S.A] [DecidableEq S.A]
  {ι : Type*} [Fintype ι]

/-- The rows of the stacks: all the kinds. -/
abbrev kRows (b : ι → S.Row) : RowSystem S :=
  RowSystem.generated ((Finset.univ.image b : Finset S.Row) : Set _)

/-- No symmetry turns a row of one kind into a row of another. -/
def Distinct (b : ι → S.Row) : Prop := ∀ i j (x : S.G), x • b i = b j → i = j

section Kinds

variable (b : ι → S.Row)

omit [Fintype S.A] in
lemma mem_kRows (w : S.Row) : w ∈ kRows b ↔ ∃ i, w ∈ rowsOf (b i) := by
  rw [RowSystem.mem_generated]
  simp only [mem_generated_singleton]
  constructor
  · rintro ⟨_, hb', g, rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
    exact ⟨i, g, rfl⟩
  · rintro ⟨i, g, rfl⟩
    exact ⟨b i, Finset.mem_coe.2 (Finset.mem_image_of_mem b (Finset.mem_univ i)), g, rfl⟩

variable {b}

omit [Fintype S.A] [DecidableEq S.A] [Fintype ι] in
lemma kind_unique (hb : Distinct b) {w : S.Row} {i j : ι} (hi : w ∈ rowsOf (b i))
    (hj : w ∈ rowsOf (b j)) : i = j := by
  obtain ⟨x, rfl⟩ := mem_generated_singleton.1 hi
  obtain ⟨y, hy⟩ := mem_generated_singleton.1 hj
  apply hb i j (y⁻¹ * x)
  rw [mul_smul, ← hy, inv_smul_smul]

variable (b) (n : ℕ)

/-- The stacks of `n` layers as colourings of the layers by rows. -/
abbrev kP : PowerSpec := (kRows b).toPower n

instance : Fintype (kP b n).G := inferInstanceAs (Fintype S.G)
instance : Fintype (kP b n).D := inferInstanceAs (Fintype (Fin n))
instance : DecidableEq (kP b n).D := inferInstanceAs (DecidableEq (Fin n))
instance : Fintype (kP b n).C := inferInstanceAs (Fintype (kRows b))
instance : DecidableEq (kP b n).C := inferInstanceAs (DecidableEq (kRows b))

/-- The kind of a row. -/
noncomputable def kind (c : (kP b n).C) : ι :=
  Classical.choose ((mem_kRows b (show kRows b from c).1).1 (show kRows b from c).2)

omit [Fintype S.A] in
lemma kind_spec (c : (kP b n).C) : (show kRows b from c).1 ∈ rowsOf (b (kind b n c)) :=
  Classical.choose_spec ((mem_kRows b (show kRows b from c).1).1 (show kRows b from c).2)

variable {b}

omit [Fintype S.A] in
lemma kind_eq_iff (hb : Distinct b) (c : (kP b n).C) (i : ι) :
    kind b n c = i ↔ (show kRows b from c).1 ∈ rowsOf (b i) :=
  ⟨fun h => h ▸ kind_spec b n c, fun h => kind_unique hb (kind_spec b n c) h⟩

omit [Fintype S.A] in
lemma kind_invariant (hb : Distinct b) : PowerSpec.IsKindInvariant (kind b n) := fun g c =>
  (kind_eq_iff n hb _ _).2 ((SubMulAction.smul_mem_iff' (rowsOf (b (kind b n c)))
    (show S.G from g) (x := (show kRows b from c).1)).2 (kind_spec b n c))

/-- The rows of kind `i` fixed by `h`, counted on the group. -/
lemma kindFix_eq (hb : Distinct b) (h : S.G) (i : ι) :
    Nat.card {c : (kP b n).C // (kP b n).col h c = c ∧ kind b n c = i} =
      orbitFix (b i) h := by
  rw [← fixRows_eq_orbitFix (rowsOf (b i)) (b i) (fun _ => mem_generated_singleton) h,
    ← natCard_fixRows]
  exact Nat.card_congr
    { toFun := fun c => ⟨⟨c.1.1, (kind_eq_iff n hb c.1 i).1 c.2.2⟩,
        Subtype.ext (show h • c.1.1 = c.1.1 from congrArg Subtype.val c.2.1)⟩
      invFun := fun w => ⟨⟨w.1.1, (mem_kRows b _).2 ⟨i, w.1.2⟩⟩,
        Subtype.ext (show h • w.1.1 = w.1.1 from congrArg Subtype.val w.2),
        (kind_eq_iff n hb _ i).2 w.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (ε : S.G →* Multiplicative (ZMod 2)) (b)

/-- The profile of `g` by kinds: whether it keeps the layers, and the rows
of each kind fixed by `g` and by `g²`. -/
def profileKinds (g : S.G) : Bool × (ι → ℕ) × (ι → ℕ) :=
  (decide (ε g = 1), fun i => orbitFix (b i) g, fun i => orbitFix (b i) (g * g))

/-- The profile by kinds from explicit lists of the orbits (cheaper for the
kernel than `orbitFix`). -/
def profileKindsL (L : ι → List S.Row) (g : S.G) : Bool × (ι → ℕ) × (ι → ℕ) :=
  (decide (ε g = 1), fun i => ((L i).filter fun w => decide (g • w = w)).length,
    fun i => ((L i).filter fun w => decide ((g * g) • w = w)).length)

omit [Fintype ι] in
lemma profileKinds_eq_list (L : ι → List S.Row) (hL : ∀ i, (L i).Nodup)
    (h1 : ∀ i (x : S.G), x • b i ∈ L i) (h2 : ∀ i, ∀ w ∈ L i, ∃ x : S.G, x • b i = w) :
    profileKinds b ε = profileKindsL ε L := funext fun g => by
  simp only [profileKinds, profileKindsL, orbitFix_eq_list _ _ (hL _) (h1 _) (h2 _)]

/-- The contribution of `g` to the generating polynomial, from its profile. -/
noncomputable def kterm (x : Bool × (ι → ℕ) × (ι → ℕ)) : MvPolynomial ι ℕ :=
  if x.1 then (∑ i, (x.2.1 i : MvPolynomial ι ℕ) * MvPolynomial.X i) ^ n
  else (∑ i, (x.2.1 i : MvPolynomial ι ℕ) * MvPolynomial.X i) ^ (n % 2) *
    (∑ i, (x.2.2 i : MvPolynomial ι ℕ) * MvPolynomial.X i ^ 2) ^ (n / 2)

variable {ε b}

/-- The product over the cycles of `g` is `kterm` of its profile. -/
lemma prod_cycles_eq_kterm (hε : S.IsFlip ε) (hb : Distinct b) (g : S.G) :
    ∏ O : Cycles ((kP b n).dom g),
        ∑ c : {c : (kP b n).C // (kP b n).col
            (g ^ minimalPeriod ((kP b n).dom g) (cycleRep ((kP b n).dom g) O)) c = c},
          (MvPolynomial.X (kind b n c) : MvPolynomial ι ℕ) ^
            minimalPeriod ((kP b n).dom g) (cycleRep ((kP b n).dom g) O) =
      kterm n (profileKinds b ε g) := by
  let F : ℕ → MvPolynomial ι ℕ := fun L =>
    ∑ c : {c : (kP b n).C // (kP b n).col (g ^ L) c = c},
      (MvPolynomial.X (kind b n c) : MvPolynomial ι ℕ) ^ L
  have hF : ∀ L, F L = ∑ i, (orbitFix (b i) (g ^ L) : MvPolynomial ι ℕ) * MvPolynomial.X i ^ L :=
    fun L => (PowerSpec.sum_fixed_kind (P := kP b n) (κ := kind b n) (g ^ L) L).trans
      (by simp only [kindFix_eq n hb])
  show ∏ O : Cycles ((kP b n).dom g), F (minimalPeriod _ (cycleRep _ O)) = _
  by_cases h : ε g = 1
  · refine (prod_cycles_of_eq_one n F ((kP b n).dom g) (hε.layerAct_of_eq_one h)).trans ?_
    simp only [hF, kterm, profileKinds, pow_one, h, decide_true, ite_true]
  · refine (prod_cycles_of_eq_rev n F ((kP b n).dom g) (hε.layerAct_of_ne_one h)).trans ?_
    simp only [hF, kterm, profileKinds, pow_one, sq, h, decide_false, Bool.false_eq_true,
      ite_false]

variable (b)

/-- The orbits of the stacks, finitely many. -/
noncomputable instance : Fintype (Quotient (orbitRel (kP b n).G (kP b n).Fun)) :=
  Fintype.ofFinite _

variable {b}

/-- The generating polynomial `P_n` by composition. -/
noncomputable def kGen (hb : Distinct b) : MvPolynomial ι ℕ :=
  ∑ Ω, PowerSpec.weightQ (PowerSpec.kindW_invariant (kind_invariant n hb)) Ω

/-- The coefficient of the monomial `s` is the number of orbits whose
composition is `s`. -/
lemma coeff_kGen (hb : Distinct b) (s : ι →₀ ℕ) :
    (kGen n hb).coeff s =
      Nat.card {Ω : Quotient (orbitRel (kP b n).G (kP b n).Fun) //
        PowerSpec.weightQ (PowerSpec.kindW_invariant (kind_invariant n hb)) Ω =
          MvPolynomial.monomial s 1} :=
  PowerSpec.coeff_kinds_poly (kind_invariant n hb) s

/-- **The formula by kinds**: `|G| · P_n = Σ_g kterm n (profileKinds g)`. -/
theorem card_mul_kGen (hε : S.IsFlip ε) (hb : Distinct b) :
    (Fintype.card S.G : MvPolynomial ι ℕ) * kGen n hb =
      ∑ g : S.G, kterm n (profileKinds b ε g) := by
  rw [show (Fintype.card S.G : MvPolynomial ι ℕ) = (Fintype.card (kP b n).G : MvPolynomial ι ℕ)
    from rfl, kGen, PowerSpec.kinds_poly (kind_invariant n hb)]
  exact Finset.sum_congr rfl fun g _ => prod_cycles_eq_kterm n hε hb g

/-- The formula through the multiset of profiles. -/
theorem card_mul_kGen_eq (hε : S.IsFlip ε) (hb : Distinct b)
    {p : Multiset (Bool × (ι → ℕ) × (ι → ℕ))}
    (hp : (Finset.univ : Finset S.G).val.map (profileKinds b ε) = p) :
    (Fintype.card S.G : MvPolynomial ι ℕ) * kGen n hb = (p.map (kterm n)).sum := by
  rw [card_mul_kGen n hε hb, Finset.sum_eq_multiset_sum,
    show (fun g => kterm n (profileKinds b ε g)) = kterm n ∘ profileKinds b ε from rfl,
    ← Multiset.map_map, hp]

end Kinds

end ColumnarSpec

end Strata.Framework
