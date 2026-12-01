module

public import ColumnarGSets.Alphabets.RowOrbits
public import Mathlib.Data.Finset.Insert

/-!
# Minimal alphabets: the syntactic congruence (Theorem C)

Which distinctions between tokens does a validity rule actually use? Two
tokens are **syntactically equivalent** for a row system `R` if they are
interchangeable in every context: for every row `w` and site `j`, putting
`a` or `b` at site `j` gives rows that are both valid or both invalid.
This is the analogue, for row systems, of the syntactic congruence of a
formal language (Myhill–Nerode).

## Main definitions

- `subst w j a`: the row `w` with the token at site `j` replaced by `a`.
- `SynEquiv R a b`: `a` and `b` are interchangeable in every context;
  `synSetoid R`: it is an equivalence relation.
- `support R`: the tokens that occur in some valid row.

## Main results

- **`mem_iff_of_synEquiv`**: membership in `R` depends only on the
  classes of the tokens. So the rule is described over the quotient
  alphabet `A / ≈`, the **minimal alphabet**.
- **`synEquiv_of_saturated`**: `≈` is the *coarsest* relation with this
  property: any map `π` of the alphabet through which validity factors
  identifies only syntactically equivalent tokens. Together with the
  previous result, `A / ≈` is the unique minimal description alphabet.
- `synEquiv_smul`: `≈` is compatible with the action of `K`.
- `smul_mem_support`, `synEquiv_of_not_mem_support`,
  `not_synEquiv_of_mem_of_not_mem`: the support is `K`-invariant and a
  union of classes, and the unused tokens form a single class.
- `synEquiv_iff_of_separates`: if the used tokens are pairwise
  distinguishable, `≈` is equality on the support plus one dead class.

## References

- Local notes `teoria-alfabetos.md` (Theorem C).
- Paper §3, `def:alphabet` (coordinate-consistency and the sub-alphabet
  `Σ'`, which is the support).
-/

@[expose] public section

namespace ColumnarGSets.Alphabets

open ColumnarGSets.Framework

variable {S : ColumnarSpec} [DecidableEq (Fin S.r)]

/-- The row `w` with the token at site `j` replaced by `a`. -/
def subst (w : S.Row) (j : Fin S.r) (a : S.A) : S.Row := Function.update (rowFun w) j a

lemma rowFun_subst (w : S.Row) (j : Fin S.r) (a : S.A) :
    rowFun (subst w j a) = Function.update (rowFun w) j a := rfl

lemma subst_self (w : S.Row) (j : Fin S.r) : subst w j (rowFun w j) = w :=
  Function.update_eq_self j (rowFun w)

variable (R : RowSystem S)

/-- **Syntactic equivalence**: `a` and `b` are interchangeable in every
context. -/
def SynEquiv (a b : S.A) : Prop := ∀ (w : S.Row) (j : Fin S.r), subst w j a ∈ R ↔ subst w j b ∈ R

/-- Syntactic equivalence is an equivalence relation. -/
def synSetoid : Setoid S.A where
  r := SynEquiv R
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h w j => (h w j).symm, fun h h' w j => (h w j).trans (h' w j)⟩

instance [Fintype S.Row] [DecidableEq S.A] [DecidablePred (· ∈ R)] (a b : S.A) :
    Decidable (SynEquiv R a b) := by
  unfold SynEquiv; infer_instance

/-! ## The rule depends only on the classes -/

/-- **Membership depends only on the syntactic classes of the tokens**:
two rows whose tokens are site by site syntactically equivalent are both
valid or both invalid. -/
theorem mem_iff_of_synEquiv {w w' : S.Row} (h : ∀ j, SynEquiv R (rowFun w j) (rowFun w' j)) :
    w ∈ R ↔ w' ∈ R := by
  classical
  suffices key : ∀ (s : Finset (Fin S.r)) (u : S.Row), (∀ j ∉ s, rowFun u j = rowFun w' j) →
      (∀ j, SynEquiv R (rowFun u j) (rowFun w' j)) → (u ∈ R ↔ w' ∈ R) by
    exact key Finset.univ w (fun j hj => absurd (Finset.mem_univ j) hj) h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u hu _
    have : u = w' := rowFun_injective (funext fun j => hu j (Finset.notMem_empty j))
    rw [this]
  | insert j s hjs ih =>
    intro u hu hsyn
    -- change site `j` of `u` to the token of `w'`
    have step : u ∈ R ↔ subst u j (rowFun w' j) ∈ R := by
      have := hsyn j u j
      rwa [subst_self] at this
    rw [step]
    apply ih
    · intro i hi
      by_cases hij : i = j
      · subst hij
        simp [rowFun_subst]
      · rw [rowFun_subst, Function.update_of_ne hij]
        exact hu i (by simp [hij, hi])
    · intro i
      by_cases hij : i = j
      · subst hij
        rw [rowFun_subst, Function.update_self]
        exact (synSetoid R).iseqv.refl _
      · rw [rowFun_subst, Function.update_of_ne hij]
        exact hsyn i

/-- **`≈` is the coarsest relation through which validity factors**: if
membership in `R` depends only on the image of the tokens under `π`, then
`π` identifies only syntactically equivalent tokens. -/
theorem synEquiv_of_saturated {B : Type*} (π : S.A → B)
    (hπ : ∀ w w' : S.Row, π ∘ rowFun w = π ∘ rowFun w' → (w ∈ R ↔ w' ∈ R))
    {a b : S.A} (hab : π a = π b) : SynEquiv R a b := by
  intro w j
  apply hπ
  funext i
  by_cases hij : i = j
  · subst hij
    simp [rowFun_subst, hab]
  · simp [rowFun_subst, Function.update_of_ne hij]

/-! ## Compatibility with `K` -/

omit [DecidableEq (Fin S.r)] in
lemma rowFun_smul_K (t : S.K) (w : S.Row) (j : Fin S.r) :
    rowFun (((1, t) : S.P × S.K) • w) j = S.atomAct t (rowFun w j) := by
  rw [rowFun_smul]
  simp

lemma smul_K_subst (t : S.K) (w : S.Row) (j : Fin S.r) (a : S.A) :
    ((1, t) : S.P × S.K) • subst w j a = subst (((1, t) : S.P × S.K) • w) j (S.atomAct t a) := by
  apply rowFun_injective
  funext i
  rw [rowFun_smul_K, rowFun_subst, rowFun_subst]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Function.update_of_ne hij, Function.update_of_ne hij, rowFun_smul_K]

omit [DecidableEq (Fin S.r)] in
lemma smul_mem_iff (g : S.P × S.K) (w : S.Row) : g • w ∈ R ↔ w ∈ R :=
  ⟨fun h => by simpa using R.smul_mem g⁻¹ h, fun h => R.smul_mem g h⟩

/-- **`≈` is compatible with `K`**: the vertical symmetries map
equivalent tokens to equivalent tokens. -/
theorem synEquiv_smul {a b : S.A} (h : SynEquiv R a b) (t : S.K) :
    SynEquiv R (S.atomAct t a) (S.atomAct t b) := by
  intro w j
  -- move the context back by `t⁻¹`
  set w₀ := ((1, t⁻¹) : S.P × S.K) • w
  have hw : w = ((1, t) : S.P × S.K) • w₀ := by
    rw [smul_smul, Prod.mk_mul_mk, mul_one, mul_inv_cancel, Prod.mk_one_one, one_smul]
  rw [hw, ← smul_K_subst, ← smul_K_subst, smul_mem_iff, smul_mem_iff]
  exact h w₀ j

/-! ## Support and unused tokens -/

/-- The tokens that occur in some valid row. -/
def support : Set S.A := {a | ∃ w ∈ R, ∃ j, rowFun w j = a}

instance [Fintype S.Row] [DecidableEq S.A] [DecidablePred (· ∈ R)] :
    DecidablePred (· ∈ support R) := fun a => by
  unfold support; exact inferInstanceAs (Decidable (∃ w ∈ R, ∃ j, rowFun w j = a))

omit [DecidableEq (Fin S.r)] in
/-- The support is `K`-invariant. -/
theorem smul_mem_support {a : S.A} (ha : a ∈ support R) (t : S.K) :
    S.atomAct t a ∈ support R := by
  obtain ⟨w, hw, j, rfl⟩ := ha
  exact ⟨((1, t) : S.P × S.K) • w, R.smul_mem _ hw, j, rowFun_smul_K t w j⟩

/-- A token that occurs in no valid row can never complete a valid row. -/
lemma subst_not_mem {a : S.A} (ha : a ∉ support R) (w : S.Row) (j : Fin S.r) :
    subst w j a ∉ R := fun h => ha ⟨_, h, j, by simp [rowFun_subst]⟩

/-- **The unused tokens form one class**: any two tokens outside the
support are syntactically equivalent. -/
theorem synEquiv_of_not_mem_support {a b : S.A} (ha : a ∉ support R) (hb : b ∉ support R) :
    SynEquiv R a b := fun w j => iff_of_false (subst_not_mem R ha w j) (subst_not_mem R hb w j)

/-- A used token is never equivalent to an unused one: the support is a
union of classes. -/
theorem not_synEquiv_of_mem_of_not_mem {a b : S.A} (ha : a ∈ support R) (hb : b ∉ support R) :
    ¬ SynEquiv R a b := by
  intro h
  obtain ⟨w, hw, j, rfl⟩ := ha
  exact subst_not_mem R hb w j ((h w j).1 (by rw [subst_self]; exact hw))

/-- **The syntactic classes when the used tokens are pairwise
distinguishable**: then `a ≈ b` iff `a = b` or both are unused. The minimal
alphabet is the support, plus (if some token is unused) one dead class. -/
theorem synEquiv_iff_of_separates
    (hsep : ∀ a b, a ∈ support R → SynEquiv R a b → a = b) (a b : S.A) :
    SynEquiv R a b ↔ a = b ∨ (a ∉ support R ∧ b ∉ support R) := by
  constructor
  · intro h
    by_cases ha : a ∈ support R
    · exact Or.inl (hsep a b ha h)
    · by_cases hb : b ∈ support R
      · exact Or.inl (hsep b a hb ((synSetoid R).iseqv.symm h)).symm
      · exact Or.inr ⟨ha, hb⟩
  · rintro (rfl | ⟨ha, hb⟩)
    · exact (synSetoid R).iseqv.refl a
    · exact synEquiv_of_not_mem_support R ha hb

/-! ## Computing with an equivalent description of the rows -/

/-- `≈` can be computed with any predicate describing the valid rows (for
instance the token-multiset description of Theorem B, which is much
cheaper to evaluate than orbit membership). -/
theorem synEquiv_iff_of_mem_iff {Q : S.Row → Prop} (hQ : ∀ w, w ∈ R ↔ Q w) (a b : S.A) :
    SynEquiv R a b ↔ ∀ (w : S.Row) (j : Fin S.r), Q (subst w j a) ↔ Q (subst w j b) := by
  simp only [SynEquiv, hQ]

omit [DecidableEq (Fin S.r)] in
/-- The support, computed with an equivalent description of the rows. -/
theorem mem_support_iff_of_mem_iff {Q : S.Row → Prop} (hQ : ∀ w, w ∈ R ↔ Q w) (a : S.A) :
    a ∈ support R ↔ ∃ w : S.Row, Q w ∧ ∃ j, rowFun w j = a := by
  simp only [support, Set.mem_ofPred_eq, hQ]

/-- Separation of the used tokens, checked with an equivalent description
of the rows. -/
theorem separates_of_mem_iff {Q : S.Row → Prop} (hQ : ∀ w, w ∈ R ↔ Q w)
    (h : ∀ a b : S.A, (∃ w : S.Row, Q w ∧ ∃ j, rowFun w j = a) →
      (∀ (w : S.Row) (j : Fin S.r), Q (subst w j a) ↔ Q (subst w j b)) → a = b) :
    ∀ a b, a ∈ support R → SynEquiv R a b → a = b := fun a b ha hab =>
  h a b ((mem_support_iff_of_mem_iff R hQ a).1 ha) ((synEquiv_iff_of_mem_iff R hQ a b).1 hab)

/-! ## Checking on the valid rows only

Whether `a ≈ b` depends only on the valid rows: a context `(w, j)` with
`subst w j a ∈ R` is a valid row `u = subst w j a` with `u j = a`, and
`subst u j b = subst w j b`. So both directions below quantify over `R`,
not over all rows (`synEquiv_of_forall_mem`, `eq_of_synEquiv_of_witness`). -/

lemma subst_subst (w : S.Row) (j : Fin S.r) (a b : S.A) : subst (subst w j a) j b = subst w j b := by
  show Function.update (Function.update (rowFun w) j a) j b = Function.update (rowFun w) j b
  exact Function.update_idem _ _ _

lemma rowFun_subst_self (w : S.Row) (j : Fin S.r) (a : S.A) : rowFun (subst w j a) j = a := by
  rw [rowFun_subst, Function.update_self]

/-- **Equivalence from the valid rows**: `a ≈ b` if replacing `a` by `b` (and
`b` by `a`) at one position of a valid row always gives a valid row. -/
theorem synEquiv_of_forall_mem {a b : S.A}
    (hab : ∀ u ∈ R, ∀ j, rowFun u j = a → subst u j b ∈ R)
    (hba : ∀ u ∈ R, ∀ j, rowFun u j = b → subst u j a ∈ R) : SynEquiv R a b := by
  intro w j
  constructor
  · intro h
    simpa [subst_subst] using hab _ h j (rowFun_subst_self w j a)
  · intro h
    simpa [subst_subst] using hba _ h j (rowFun_subst_self w j b)

/-- **Separation from one witness**: if some valid row `w` has `a` at
position `j`, and every token `c` that keeps `subst w j c` valid has the same
class `π c = π a`, then every `b ≈ a` has the class of `a`. -/
theorem eq_of_synEquiv_of_witness {B : Type*} (π : S.A → B) {a b : S.A} {w : S.Row}
    (hw : w ∈ R) {j : Fin S.r} (hwj : rowFun w j = a)
    (hsep : ∀ c, subst w j c ∈ R → π c = π a) (hab : SynEquiv R a b) : π a = π b := by
  have hwa : subst w j a = w := by rw [← hwj]; exact subst_self w j
  have : subst w j b ∈ R := (hab w j).1 (by rw [hwa]; exact hw)
  exact (hsep b this).symm

end ColumnarGSets.Alphabets
