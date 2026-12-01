module

public import ColumnarGSets.Alphabets.Minimal
public import ColumnarGSets.Instances.JAM.Extended
public meta import ColumnarGSets.Alphabets.Minimal
public meta import ColumnarGSets.Instances.JAM.Extended
public meta import ColumnarGSets.Instances.JAM.Spec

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

The checks use the token-multiset description of the rows (Theorem B,
`Instances/JAM/RowOrbits.lean`, `Instances/JAM/Extended.lean`) through
`synEquiv_iff_of_mem_iff` and `mem_support_iff_of_mem_iff`: deciding
`≈` directly from orbit membership enumerates the group for every one of
millions of rows and is too slow for the three-species options.

## References

- Local notes `teoria-alfabetos.md` (Theorem C); paper `tab:options`.
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets

/-! ### PL -/

/-- The rows of PL, described by their token multisets (Theorem B). -/
abbrev Q_PL (w : (jamSpec (Unit) .planar).Row) : Prop := tokens w = ({.zero, .pos (), .pos ()} : Multiset (jamSpec (Unit) .planar).A)

lemma mem_iff_Q_PL (w : (jamSpec (Unit) .planar).Row) : w ∈ plRows ↔ Q_PL w := plRows_tokens w

theorem support_PL (a : (jamSpec (Unit) .planar).A) :
    a ∈ support plRows ↔ a ∈ ({.zero, .pos ()} : Finset (jamSpec (Unit) .planar).A) := by
  rw [mem_support_iff_of_mem_iff _ mem_iff_Q_PL]
  revert a
  native_decide

theorem minimal_PL : ∀ a b : (jamSpec (Unit) .planar).A, a ∈ support plRows → SynEquiv plRows a b → a = b :=
  separates_of_mem_iff _ mem_iff_Q_PL (by native_decide)

theorem synEquiv_PL_iff (a b : (jamSpec (Unit) .planar).A) :
    SynEquiv plRows a b ↔ a = b ∨ (a ∉ support plRows ∧ b ∉ support plRows) :=
  synEquiv_iff_of_separates _ minimal_PL a b

/-! ### BPL -/

/-- The rows of BPL, described by their token multisets (Theorem B). -/
abbrev Q_BPL (w : (jamSpec (Fin 2) .planar).Row) : Prop := tokens w = ({.zero, .pos 0, .pos 1} : Multiset (jamSpec (Fin 2) .planar).A)

lemma mem_iff_Q_BPL (w : (jamSpec (Fin 2) .planar).Row) : w ∈ bplRows ↔ Q_BPL w := bplRows_tokens w

theorem support_BPL (a : (jamSpec (Fin 2) .planar).A) :
    a ∈ support bplRows ↔ a ∈ ({.zero, .pos 0, .pos 1} : Finset (jamSpec (Fin 2) .planar).A) := by
  rw [mem_support_iff_of_mem_iff _ mem_iff_Q_BPL]
  revert a
  native_decide

theorem minimal_BPL : ∀ a b : (jamSpec (Fin 2) .planar).A, a ∈ support bplRows → SynEquiv bplRows a b → a = b :=
  separates_of_mem_iff _ mem_iff_Q_BPL (by native_decide)

theorem synEquiv_BPL_iff (a b : (jamSpec (Fin 2) .planar).A) :
    SynEquiv bplRows a b ↔ a = b ∨ (a ∉ support bplRows ∧ b ∉ support bplRows) :=
  synEquiv_iff_of_separates _ minimal_BPL a b

/-! ### BU -/

/-- The rows of BU, described by their token multisets (Theorem B). -/
abbrev Q_BU (w : (jamSpec (Fin 2) .buckled).Row) : Prop := tokens w = ({.zero, .pos 0, .neg 0} : Multiset (jamSpec (Fin 2) .buckled).A)

lemma mem_iff_Q_BU (w : (jamSpec (Fin 2) .buckled).Row) : w ∈ buRows ↔ Q_BU w := buRows_tokens w

theorem support_BU (a : (jamSpec (Fin 2) .buckled).A) :
    a ∈ support buRows ↔ a ∈ ({.zero, .pos 0, .neg 0} : Finset (jamSpec (Fin 2) .buckled).A) := by
  rw [mem_support_iff_of_mem_iff _ mem_iff_Q_BU]
  revert a
  native_decide

theorem minimal_BU : ∀ a b : (jamSpec (Fin 2) .buckled).A, a ∈ support buRows → SynEquiv buRows a b → a = b :=
  separates_of_mem_iff _ mem_iff_Q_BU (by native_decide)

theorem synEquiv_BU_iff (a b : (jamSpec (Fin 2) .buckled).A) :
    SynEquiv buRows a b ↔ a = b ∨ (a ∉ support buRows ∧ b ∉ support buRows) :=
  synEquiv_iff_of_separates _ minimal_BU a b

/-! ### BBU -/

/-- The rows of BBU, described by their token multisets (Theorem B). -/
abbrev Q_BBU (w : (jamSpec (Fin 2) .buckled).Row) : Prop := tokens w = ({.zero, .pos 0, .neg 1} : Multiset (jamSpec (Fin 2) .buckled).A) ∨ tokens w = ({.zero, .neg 0, .pos 1} : Multiset (jamSpec (Fin 2) .buckled).A)

lemma mem_iff_Q_BBU (w : (jamSpec (Fin 2) .buckled).Row) : w ∈ bbuRows ↔ Q_BBU w := bbuRows_tokens w

theorem support_BBU (a : (jamSpec (Fin 2) .buckled).A) :
    a ∈ support bbuRows ↔ a ∈ ({.zero, .pos 0, .neg 1, .neg 0, .pos 1} : Finset (jamSpec (Fin 2) .buckled).A) := by
  rw [mem_support_iff_of_mem_iff _ mem_iff_Q_BBU]
  revert a
  native_decide

theorem minimal_BBU : ∀ a b : (jamSpec (Fin 2) .buckled).A, a ∈ support bbuRows → SynEquiv bbuRows a b → a = b :=
  separates_of_mem_iff _ mem_iff_Q_BBU (by native_decide)

theorem synEquiv_BBU_iff (a b : (jamSpec (Fin 2) .buckled).A) :
    SynEquiv bbuRows a b ↔ a = b ∨ (a ∉ support bbuRows ∧ b ∉ support bbuRows) :=
  synEquiv_iff_of_separates _ minimal_BBU a b

/-! ### opt5 -/

/-- The rows of opt5, described by their token multisets (Theorem B). -/
abbrev Q_opt5 (w : (jamSpec (Fin 2) .planar).Row) : Prop := tokens w = ({.zero, .fixed 0, .pair 1 1} : Multiset (jamSpec (Fin 2) .planar).A)

lemma mem_iff_Q_opt5 (w : (jamSpec (Fin 2) .planar).Row) : w ∈ opt5Rows ↔ Q_opt5 w := opt5Rows_tokens w

theorem support_opt5 (a : (jamSpec (Fin 2) .planar).A) :
    a ∈ support opt5Rows ↔ a ∈ ({.zero, .fixed 0, .pair 1 1} : Finset (jamSpec (Fin 2) .planar).A) := by
  rw [mem_support_iff_of_mem_iff _ mem_iff_Q_opt5]
  revert a
  native_decide

theorem minimal_opt5 : ∀ a b : (jamSpec (Fin 2) .planar).A, a ∈ support opt5Rows → SynEquiv opt5Rows a b → a = b :=
  separates_of_mem_iff _ mem_iff_Q_opt5 (by native_decide)

theorem synEquiv_opt5_iff (a b : (jamSpec (Fin 2) .planar).A) :
    SynEquiv opt5Rows a b ↔ a = b ∨ (a ∉ support opt5Rows ∧ b ∉ support opt5Rows) :=
  synEquiv_iff_of_separates _ minimal_opt5 a b

/-! ### opt6 -/

/-- The rows of opt6, described by their token multisets (Theorem B). -/
abbrev Q_opt6 (w : (jamSpec (Fin 2) .buckled).Row) : Prop := tokens w = ({.fixed 0, .pos 1, .neg 1} : Multiset (jamSpec (Fin 2) .buckled).A)

lemma mem_iff_Q_opt6 (w : (jamSpec (Fin 2) .buckled).Row) : w ∈ opt6Rows ↔ Q_opt6 w := opt6Rows_tokens w

theorem support_opt6 (a : (jamSpec (Fin 2) .buckled).A) :
    a ∈ support opt6Rows ↔ a ∈ ({.fixed 0, .pos 1, .neg 1} : Finset (jamSpec (Fin 2) .buckled).A) := by
  rw [mem_support_iff_of_mem_iff _ mem_iff_Q_opt6]
  revert a
  native_decide

theorem minimal_opt6 : ∀ a b : (jamSpec (Fin 2) .buckled).A, a ∈ support opt6Rows → SynEquiv opt6Rows a b → a = b :=
  separates_of_mem_iff _ mem_iff_Q_opt6 (by native_decide)

theorem synEquiv_opt6_iff (a b : (jamSpec (Fin 2) .buckled).A) :
    SynEquiv opt6Rows a b ↔ a = b ∨ (a ∉ support opt6Rows ∧ b ∉ support opt6Rows) :=
  synEquiv_iff_of_separates _ minimal_opt6 a b

/-! ### opt7 -/

/-- The rows of opt7, described by their token multisets (Theorem B). -/
abbrev Q_opt7 (w : (jamSpec (Fin 3) .buckled).Row) : Prop := tokens w = ({.zero, .fixed 0, .pair 1 2} : Multiset (jamSpec (Fin 3) .buckled).A) ∨ tokens w = ({.zero, .fixed 0, .pair 2 1} : Multiset (jamSpec (Fin 3) .buckled).A)

lemma mem_iff_Q_opt7 (w : (jamSpec (Fin 3) .buckled).Row) : w ∈ opt7Rows ↔ Q_opt7 w := opt7Rows_tokens w

theorem support_opt7 (a : (jamSpec (Fin 3) .buckled).A) :
    a ∈ support opt7Rows ↔ a ∈ ({.zero, .fixed 0, .pair 1 2, .pair 2 1} : Finset (jamSpec (Fin 3) .buckled).A) := by
  rw [mem_support_iff_of_mem_iff _ mem_iff_Q_opt7]
  revert a
  native_decide

/-- **Option 7 is not minimal**: the two orientations of the Janus pair,
`(+k−l)` and `(+l−k)`, are interchangeable in every context. The validity
rule of Janus 1H does not see the orientation of the pair; only the group
(the sign flip) does. -/
theorem synEquiv_opt7_janus : SynEquiv opt7Rows (.pair 1 2) (.pair 2 1) :=
  (synEquiv_iff_of_mem_iff _ mem_iff_Q_opt7 _ _).2 (by native_decide)

/-- The syntactic class of a token of option 7: the two Janus orientations
are identified, every other token is its own class. -/
def janusClass (a : (jamSpec (Fin 3) .buckled).A) : (jamSpec (Fin 3) .buckled).A :=
  match a with
  | .pair 2 1 => .pair 1 2
  | a => a

/-- Apart from the two Janus orientations, the used tokens of option 7 are
pairwise distinguishable: used tokens are equivalent only if they have the
same `janusClass`. -/
theorem minimal_opt7 : ∀ a b : (jamSpec (Fin 3) .buckled).A, a ∈ support opt7Rows →
    SynEquiv opt7Rows a b → janusClass a = janusClass b := by
  have h : ∀ a b : (jamSpec (Fin 3) .buckled).A, (∃ w, Q_opt7 w ∧ ∃ j, rowFun w j = a) →
      (∀ (w : (jamSpec (Fin 3) .buckled).Row) (j : Fin (jamSpec (Fin 3) .buckled).r),
        Q_opt7 (subst w j a) ↔ Q_opt7 (subst w j b)) →
      janusClass a = janusClass b := by
    native_decide
  exact fun a b ha hab => h a b ((mem_support_iff_of_mem_iff _ mem_iff_Q_opt7 a).1 ha)
    ((synEquiv_iff_of_mem_iff _ mem_iff_Q_opt7 a b).1 hab)

/-! ### opt8 -/

/-- The rows of opt8, described by their token multisets (Theorem B). -/
abbrev Q_opt8 (w : (jamSpec (Fin 3) .buckled).Row) : Prop := tokens w = ({.fixed 0, .pos 1, .neg 2} : Multiset (jamSpec (Fin 3) .buckled).A) ∨ tokens w = ({.fixed 0, .neg 1, .pos 2} : Multiset (jamSpec (Fin 3) .buckled).A)

lemma mem_iff_Q_opt8 (w : (jamSpec (Fin 3) .buckled).Row) : w ∈ opt8Rows ↔ Q_opt8 w := opt8Rows_tokens w

theorem support_opt8 (a : (jamSpec (Fin 3) .buckled).A) :
    a ∈ support opt8Rows ↔ a ∈ ({.fixed 0, .pos 1, .neg 2, .neg 1, .pos 2} : Finset (jamSpec (Fin 3) .buckled).A) := by
  rw [mem_support_iff_of_mem_iff _ mem_iff_Q_opt8]
  revert a
  native_decide

theorem minimal_opt8 : ∀ a b : (jamSpec (Fin 3) .buckled).A, a ∈ support opt8Rows → SynEquiv opt8Rows a b → a = b :=
  separates_of_mem_iff _ mem_iff_Q_opt8 (by native_decide)

theorem synEquiv_opt8_iff (a b : (jamSpec (Fin 3) .buckled).A) :
    SynEquiv opt8Rows a b ↔ a = b ∨ (a ∉ support opt8Rows ∧ b ∉ support opt8Rows) :=
  synEquiv_iff_of_separates _ minimal_opt8 a b

end ColumnarGSets.Instances.JAM
