module

public import ColumnarGSets.Alphabets.Minimal
public import ColumnarGSets.Instances.JAM.Extended

/-!
# Minimal alphabets of the JAM options (Theorem C for JAM)

For seven of the eight canonical options, the syntactic congruence `≈`
separates every pair of tokens that occur in valid rows. With the generic
results of `Alphabets/Minimal.lean` (the unused tokens form a single
class), the minimal alphabet of those options is exactly their
**support**, the tokens of `tab:options`. The exception is option 7
(Janus 1H), whose rule cannot tell the two orientations of the Janus pair
apart.

| option | support (minimal alphabet) |
|---|---|
| PL  | `+0, +j` |
| BPL | `+0, +j, +k` |
| BU  | `+0, +j, −j` |
| BBU | `+0, +j, −j, +k, −k` |
| 5   | `+0, *j, (+k−k)` |
| 6   | `*j, +k, −k` |
| 7   | `+0, *j, (+k−l), (+l−k)` |
| 8   | `*j, +k, −k, +l, −l` |

## Main results

- `support_*`: the support of each option, listed explicitly.
- `minimal_*`: a used token is equivalent only to itself.
- **`synEquiv_*_iff`**: hence (generic `synEquiv_iff_of_separates`)
  `a ≈ b ↔ a = b ∨ (a, b both unused)`: the minimal alphabet is the support.
  This holds for seven of the eight options.
- **`synEquiv_opt7_janus`**: the exception. In option 7 (Janus 1H) the two
  orientations `(+k−l)` and `(+l−k)` of the Janus pair are interchangeable
  in every context: the validity rule does not see the orientation, only the
  sign flip of the group does. The minimal description alphabet of option 7
  has three used classes, `+0`, `*j` and "a Janus pair" (`minimal_opt7`).

## Implementation notes

Every option is the orbit of one base row `b`, and `≈` only depends on the
valid rows (`synEquiv_of_forall_mem`, `eq_of_synEquiv_of_witness`). So the
checks run on the twelve rows `x • b` of the orbit (`mem_support_of_orbit`,
`class_eq_of_orbit`, `synEquiv_of_orbit`), with the token-multiset
description of the rows (Theorem B, `Instances/JAM/RowOrbits.lean`,
`Instances/JAM/Extended.lean`) for the membership of the substituted rows:
`|A| · 12 · 3 · |A|` multiset comparisons, instead of all rows and all
contexts.

## References

- Local notes `teoria-alfabetos.md` (Theorem C); paper `tab:options`.
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets

/-! ### On the orbit of a base row -/

section Orbit

variable {Atom : Type} [Fintype Atom] [DecidableEq Atom] {o : OptionType}
  {R : RowSystem (jamSpec Atom o)} {b₀ : (jamSpec Atom o).Row}

/-- The row number `x` of the orbit of `b₀`. -/
abbrev orbitRow (b₀ : (jamSpec Atom o).Row) (x : ℕ) : (jamSpec Atom o).Row :=
  (jamElt x : (jamSpec Atom o).P × (jamSpec Atom o).K) • b₀

omit [Fintype Atom] [DecidableEq Atom] in
/-- The support of an orbit: the tokens of its twelve rows. -/
lemma mem_support_of_orbit (hR : ∀ w, w ∈ R ↔ ∃ x < 12, orbitRow b₀ x = w)
    (a : (jamSpec Atom o).A) :
    a ∈ support R ↔ ∃ x < 12, ∃ j, rowFun (orbitRow b₀ x) j = a := by
  simp only [support, Set.mem_ofPred_eq, hR]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, j, hj⟩
    exact ⟨x, hx, j, hj⟩
  · rintro ⟨x, hx, j, hj⟩
    exact ⟨_, ⟨x, hx, rfl⟩, j, hj⟩

omit [Fintype Atom] [DecidableEq Atom] in
/-- **Separation on the orbit**: if every used token `a` sits at some
position `j` of an orbit row from which only tokens of the class of `a`
can replace it, then `≈` refines the class `π` on the support. -/
lemma class_eq_of_orbit {B : Type*} (π : (jamSpec Atom o).A → B)
    (hR : ∀ w, w ∈ R ↔ ∃ x < 12, orbitRow b₀ x = w) {Q : (jamSpec Atom o).Row → Prop}
    (hQ : ∀ w, w ∈ R ↔ Q w)
    (h : ∀ a, (∃ x < 12, ∃ j, rowFun (orbitRow b₀ x) j = a) →
      ∃ x < 12, ∃ j, rowFun (orbitRow b₀ x) j = a ∧ ∀ c, Q (subst (orbitRow b₀ x) j c) → π c = π a) :
    ∀ a b, a ∈ support R → SynEquiv R a b → π a = π b := by
  intro a b ha hab
  obtain ⟨x, hx, j, hj, hsep⟩ := h a ((mem_support_of_orbit hR a).1 ha)
  exact eq_of_synEquiv_of_witness R π ((hR _).2 ⟨x, hx, rfl⟩) hj
    (fun c hc => hsep c ((hQ _).1 hc)) hab

omit [Fintype Atom] [DecidableEq Atom] in
/-- **Equivalence on the orbit**: `a ≈ b` if exchanging them at one position
of an orbit row keeps it valid. -/
lemma synEquiv_of_orbit (hR : ∀ w, w ∈ R ↔ ∃ x < 12, orbitRow b₀ x = w)
    {Q : (jamSpec Atom o).Row → Prop} (hQ : ∀ w, w ∈ R ↔ Q w) {a b : (jamSpec Atom o).A}
    (hab : ∀ x < 12, ∀ j, rowFun (orbitRow b₀ x) j = a → Q (subst (orbitRow b₀ x) j b))
    (hba : ∀ x < 12, ∀ j, rowFun (orbitRow b₀ x) j = b → Q (subst (orbitRow b₀ x) j a)) :
    SynEquiv R a b := by
  refine synEquiv_of_forall_mem R (fun u hu j hj => ?_) (fun u hu j hj => ?_)
  · obtain ⟨x, hx, rfl⟩ := (hR u).1 hu
    exact (hQ _).2 (hab x hx j hj)
  · obtain ⟨x, hx, rfl⟩ := (hR u).1 hu
    exact (hQ _).2 (hba x hx j hj)

omit [Fintype Atom] [DecidableEq Atom] in
/-- **Equivalence on the orbit, by classes**: tokens with the same class `π`
are equivalent if exchanging any two of them at one position of an orbit
row keeps it valid. -/
lemma synEquiv_of_orbit_class {B : Type*} (π : (jamSpec Atom o).A → B)
    (hR : ∀ w, w ∈ R ↔ ∃ x < 12, orbitRow b₀ x = w)
    {Q : (jamSpec Atom o).Row → Prop} (hQ : ∀ w, w ∈ R ↔ Q w)
    (h : ∀ a b, π a = π b → ∀ x < 12, ∀ j, rowFun (orbitRow b₀ x) j = a →
      Q (subst (orbitRow b₀ x) j b))
    {a b : (jamSpec Atom o).A} (hab : π a = π b) : SynEquiv R a b :=
  synEquiv_of_orbit hR hQ (h a b hab) (h b a hab.symm)

end Orbit

/-! ### PL -/

/-- The rows of PL, described by their token multisets (Theorem B). -/
abbrev Q_PL (w : (jamSpec (Unit) .planar).Row) : Prop := tokens w = ({.zero, .pos (), .pos ()} : Multiset (jamSpec (Unit) .planar).A)

lemma mem_iff_Q_PL (w : (jamSpec (Unit) .planar).Row) : w ∈ plRows ↔ Q_PL w := plRows_tokens w

theorem support_PL (a : (jamSpec (Unit) .planar).A) :
    a ∈ support plRows ↔ a ∈ ({.zero, .pos ()} : Finset (jamSpec (Unit) .planar).A) := by
  refine (mem_support_of_orbit (R := plRows) (mem_generated_single_iff _) a).trans ?_
  revert a
  decide +kernel

theorem minimal_PL : ∀ a b : (jamSpec (Unit) .planar).A, a ∈ support plRows → SynEquiv plRows a b → a = b :=
  class_eq_of_orbit id (mem_generated_single_iff _) mem_iff_Q_PL (by decide +kernel)

theorem synEquiv_PL_iff (a b : (jamSpec (Unit) .planar).A) :
    SynEquiv plRows a b ↔ a = b ∨ (a ∉ support plRows ∧ b ∉ support plRows) :=
  synEquiv_iff_of_separates _ minimal_PL a b

/-! ### BPL -/

/-- The rows of BPL, described by their token multisets (Theorem B). -/
abbrev Q_BPL (w : (jamSpec (Fin 2) .planar).Row) : Prop := tokens w = ({.zero, .pos 0, .pos 1} : Multiset (jamSpec (Fin 2) .planar).A)

lemma mem_iff_Q_BPL (w : (jamSpec (Fin 2) .planar).Row) : w ∈ bplRows ↔ Q_BPL w := bplRows_tokens w

theorem support_BPL (a : (jamSpec (Fin 2) .planar).A) :
    a ∈ support bplRows ↔ a ∈ ({.zero, .pos 0, .pos 1} : Finset (jamSpec (Fin 2) .planar).A) := by
  refine (mem_support_of_orbit (R := bplRows) (mem_generated_single_iff _) a).trans ?_
  revert a
  decide +kernel

theorem minimal_BPL : ∀ a b : (jamSpec (Fin 2) .planar).A, a ∈ support bplRows → SynEquiv bplRows a b → a = b :=
  class_eq_of_orbit id (mem_generated_single_iff _) mem_iff_Q_BPL (by decide +kernel)

theorem synEquiv_BPL_iff (a b : (jamSpec (Fin 2) .planar).A) :
    SynEquiv bplRows a b ↔ a = b ∨ (a ∉ support bplRows ∧ b ∉ support bplRows) :=
  synEquiv_iff_of_separates _ minimal_BPL a b

/-! ### BU -/

/-- The rows of BU, described by their token multisets (Theorem B). -/
abbrev Q_BU (w : (jamSpec (Fin 2) .buckled).Row) : Prop := tokens w = ({.zero, .pos 0, .neg 0} : Multiset (jamSpec (Fin 2) .buckled).A)

lemma mem_iff_Q_BU (w : (jamSpec (Fin 2) .buckled).Row) : w ∈ buRows ↔ Q_BU w := buRows_tokens w

theorem support_BU (a : (jamSpec (Fin 2) .buckled).A) :
    a ∈ support buRows ↔ a ∈ ({.zero, .pos 0, .neg 0} : Finset (jamSpec (Fin 2) .buckled).A) := by
  refine (mem_support_of_orbit (R := buRows) (mem_generated_single_iff _) a).trans ?_
  revert a
  decide +kernel

theorem minimal_BU : ∀ a b : (jamSpec (Fin 2) .buckled).A, a ∈ support buRows → SynEquiv buRows a b → a = b :=
  class_eq_of_orbit id (mem_generated_single_iff _) mem_iff_Q_BU (by decide +kernel)

theorem synEquiv_BU_iff (a b : (jamSpec (Fin 2) .buckled).A) :
    SynEquiv buRows a b ↔ a = b ∨ (a ∉ support buRows ∧ b ∉ support buRows) :=
  synEquiv_iff_of_separates _ minimal_BU a b

/-! ### BBU -/

/-- The rows of BBU, described by their token multisets (Theorem B). -/
abbrev Q_BBU (w : (jamSpec (Fin 2) .buckled).Row) : Prop := tokens w = ({.zero, .pos 0, .neg 1} : Multiset (jamSpec (Fin 2) .buckled).A) ∨ tokens w = ({.zero, .neg 0, .pos 1} : Multiset (jamSpec (Fin 2) .buckled).A)

lemma mem_iff_Q_BBU (w : (jamSpec (Fin 2) .buckled).Row) : w ∈ bbuRows ↔ Q_BBU w := bbuRows_tokens w

theorem support_BBU (a : (jamSpec (Fin 2) .buckled).A) :
    a ∈ support bbuRows ↔ a ∈ ({.zero, .pos 0, .neg 1, .neg 0, .pos 1} : Finset (jamSpec (Fin 2) .buckled).A) := by
  refine (mem_support_of_orbit (R := bbuRows) (mem_generated_single_iff _) a).trans ?_
  revert a
  decide +kernel

theorem minimal_BBU : ∀ a b : (jamSpec (Fin 2) .buckled).A, a ∈ support bbuRows → SynEquiv bbuRows a b → a = b :=
  class_eq_of_orbit id (mem_generated_single_iff _) mem_iff_Q_BBU (by decide +kernel)

theorem synEquiv_BBU_iff (a b : (jamSpec (Fin 2) .buckled).A) :
    SynEquiv bbuRows a b ↔ a = b ∨ (a ∉ support bbuRows ∧ b ∉ support bbuRows) :=
  synEquiv_iff_of_separates _ minimal_BBU a b

/-! ### opt5 -/

/-- The rows of opt5, described by their token multisets (Theorem B). -/
abbrev Q_opt5 (w : (jamSpec (Fin 2) .planar).Row) : Prop := tokens w = ({.zero, .fixed 0, .pair 1 1} : Multiset (jamSpec (Fin 2) .planar).A)

lemma mem_iff_Q_opt5 (w : (jamSpec (Fin 2) .planar).Row) : w ∈ opt5Rows ↔ Q_opt5 w := opt5Rows_tokens w

theorem support_opt5 (a : (jamSpec (Fin 2) .planar).A) :
    a ∈ support opt5Rows ↔ a ∈ ({.zero, .fixed 0, .pair 1 1} : Finset (jamSpec (Fin 2) .planar).A) := by
  refine (mem_support_of_orbit (R := opt5Rows) (mem_generated_single_iff _) a).trans ?_
  revert a
  decide +kernel

theorem minimal_opt5 : ∀ a b : (jamSpec (Fin 2) .planar).A, a ∈ support opt5Rows → SynEquiv opt5Rows a b → a = b :=
  class_eq_of_orbit id (mem_generated_single_iff _) mem_iff_Q_opt5 (by decide +kernel)

theorem synEquiv_opt5_iff (a b : (jamSpec (Fin 2) .planar).A) :
    SynEquiv opt5Rows a b ↔ a = b ∨ (a ∉ support opt5Rows ∧ b ∉ support opt5Rows) :=
  synEquiv_iff_of_separates _ minimal_opt5 a b

/-! ### opt6 -/

/-- The rows of opt6, described by their token multisets (Theorem B). -/
abbrev Q_opt6 (w : (jamSpec (Fin 2) .buckled).Row) : Prop := tokens w = ({.fixed 0, .pos 1, .neg 1} : Multiset (jamSpec (Fin 2) .buckled).A)

lemma mem_iff_Q_opt6 (w : (jamSpec (Fin 2) .buckled).Row) : w ∈ opt6Rows ↔ Q_opt6 w := opt6Rows_tokens w

theorem support_opt6 (a : (jamSpec (Fin 2) .buckled).A) :
    a ∈ support opt6Rows ↔ a ∈ ({.fixed 0, .pos 1, .neg 1} : Finset (jamSpec (Fin 2) .buckled).A) := by
  refine (mem_support_of_orbit (R := opt6Rows) (mem_generated_single_iff _) a).trans ?_
  revert a
  decide +kernel

theorem minimal_opt6 : ∀ a b : (jamSpec (Fin 2) .buckled).A, a ∈ support opt6Rows → SynEquiv opt6Rows a b → a = b :=
  class_eq_of_orbit id (mem_generated_single_iff _) mem_iff_Q_opt6 (by decide +kernel)

theorem synEquiv_opt6_iff (a b : (jamSpec (Fin 2) .buckled).A) :
    SynEquiv opt6Rows a b ↔ a = b ∨ (a ∉ support opt6Rows ∧ b ∉ support opt6Rows) :=
  synEquiv_iff_of_separates _ minimal_opt6 a b

/-! ### opt7 -/

/-- The rows of opt7, described by their token multisets (Theorem B). -/
abbrev Q_opt7 (w : (jamSpec (Fin 3) .buckled).Row) : Prop := tokens w = ({.zero, .fixed 0, .pair 1 2} : Multiset (jamSpec (Fin 3) .buckled).A) ∨ tokens w = ({.zero, .fixed 0, .pair 2 1} : Multiset (jamSpec (Fin 3) .buckled).A)

lemma mem_iff_Q_opt7 (w : (jamSpec (Fin 3) .buckled).Row) : w ∈ opt7Rows ↔ Q_opt7 w := opt7Rows_tokens w

theorem support_opt7 (a : (jamSpec (Fin 3) .buckled).A) :
    a ∈ support opt7Rows ↔ a ∈ ({.zero, .fixed 0, .pair 1 2, .pair 2 1} : Finset (jamSpec (Fin 3) .buckled).A) := by
  refine (mem_support_of_orbit (R := opt7Rows) (mem_generated_single_iff _) a).trans ?_
  revert a
  decide +kernel

/-- The syntactic class of a token of option 7: the two Janus orientations
are identified, every other token is its own class. -/
def janusClass (a : (jamSpec (Fin 3) .buckled).A) : (jamSpec (Fin 3) .buckled).A :=
  match a with
  | .pair 2 1 => .pair 1 2
  | a => a

/-- **Option 7 is not minimal**: the two orientations of the Janus pair,
`(+k−l)` and `(+l−k)`, are interchangeable in every context. The validity
rule of Janus 1H does not see the orientation of the pair; only the group
(the sign flip) does. -/
theorem synEquiv_opt7_janus : SynEquiv opt7Rows (.pair 1 2) (.pair 2 1) :=
  synEquiv_of_orbit_class janusClass (mem_generated_single_iff _) mem_iff_Q_opt7
    (by decide +kernel) rfl

/-- Apart from the two Janus orientations, the used tokens of option 7 are
pairwise distinguishable: used tokens are equivalent only if they have the
same `janusClass`. -/
theorem minimal_opt7 : ∀ a b : (jamSpec (Fin 3) .buckled).A, a ∈ support opt7Rows →
    SynEquiv opt7Rows a b → janusClass a = janusClass b :=
  class_eq_of_orbit janusClass (mem_generated_single_iff _) mem_iff_Q_opt7 (by decide +kernel)

/-! ### opt8 -/

/-- The rows of opt8, described by their token multisets (Theorem B). -/
abbrev Q_opt8 (w : (jamSpec (Fin 3) .buckled).Row) : Prop := tokens w = ({.fixed 0, .pos 1, .neg 2} : Multiset (jamSpec (Fin 3) .buckled).A) ∨ tokens w = ({.fixed 0, .neg 1, .pos 2} : Multiset (jamSpec (Fin 3) .buckled).A)

lemma mem_iff_Q_opt8 (w : (jamSpec (Fin 3) .buckled).Row) : w ∈ opt8Rows ↔ Q_opt8 w := opt8Rows_tokens w

theorem support_opt8 (a : (jamSpec (Fin 3) .buckled).A) :
    a ∈ support opt8Rows ↔ a ∈ ({.fixed 0, .pos 1, .neg 2, .neg 1, .pos 2} : Finset (jamSpec (Fin 3) .buckled).A) := by
  refine (mem_support_of_orbit (R := opt8Rows) (mem_generated_single_iff _) a).trans ?_
  revert a
  decide +kernel

theorem minimal_opt8 : ∀ a b : (jamSpec (Fin 3) .buckled).A, a ∈ support opt8Rows → SynEquiv opt8Rows a b → a = b :=
  class_eq_of_orbit id (mem_generated_single_iff _) mem_iff_Q_opt8 (by decide +kernel)

theorem synEquiv_opt8_iff (a b : (jamSpec (Fin 3) .buckled).A) :
    SynEquiv opt8Rows a b ↔ a = b ∨ (a ∉ support opt8Rows ∧ b ∉ support opt8Rows) :=
  synEquiv_iff_of_separates _ minimal_opt8 a b

end ColumnarGSets.Instances.JAM
