module

public import ColumnarGSets.Instances.JAM.Enumeration
public import ColumnarGSets.Instances.JAM.Extended
public import ColumnarGSets.Instances.JAM.Dichotomy
public import ColumnarGSets.Instances.JAM.ChainMarks
public import ColumnarGSets.Instances.JAM.Isomorphisms
public import ColumnarGSets.Instances.JAM.ClosedForms
public import ColumnarGSets.Burnside.Marks
public import ColumnarGSets.Alphabets.VerticalSlots
public import ColumnarGSets.Instances.JAM.Chirality
public import ColumnarGSets.Instances.JAM.Slots
public import ColumnarGSets.Instances.JAM.Minimal
public import ColumnarGSets.Instances.JAM.OrbitTypes
public import ColumnarGSets.Instances.Square.Subgroups
public import ColumnarGSets.Instances.Rectangle.OrbitTypes
public import ColumnarGSets.Instances.Square.NonIso
public import ColumnarGSets.Instances.Rectangle.NonIso

/-!
# Audit: the main theorems use only the standard axioms

Theorem 5.7 (the eight JAM options, every `n ≥ 2`), Proposition 5.10, the
marks of the ten subgroups `Uᵢ` on `X_n` for the eight JAM options (every
`n`), the isomorphisms opt5 ≅ BPL, opt6 ≅ BU, opt7 ≅ opt8 ≅ BBU, the
classification of the subgroups of `S₃ × ℤ/2`, `D₄ × ℤ/2` and `D₂ × ℤ/2`
with their tables of marks, the orbit types (USCI-CF exponents) of JAM and
of the rectangular cell, and the results on the square and rectangular
cells (orbit counts for every `n`, failure of Theorem 3.10, the
(non-)isomorphisms between options) depend only on `propext`,
`Classical.choice` and `Quot.sound`: no `native_decide` (whose axiom
`Lean.ofReduceBool` trusts the compiler).

The finite data they need are checked by the kernel (`decide +kernel`):
row counts and row marks on the group (`orbitFix`, `orbitMark`,
`FlipSpec.orbitFix`), subgroup classifications and tables of marks on
Cayley models with bit masks (`Framework/SubgroupLattice.lean`).

Each check below fails the build if the axioms of its theorem change.
No module of the library uses `native_decide` any more (since
2026-12-01): every finite check is a kernel decision. The numerical values
of `tab:fixed` and of the number of configurations are corollaries of the
general counts (`card_fixed_*`, `numOrbits_*`).
-/

namespace ColumnarGSets.Audit

open ColumnarGSets.Instances.JAM

/-- info: 'ColumnarGSets.Instances.JAM.card_orbits_PL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_PL

/-- info: 'ColumnarGSets.Instances.JAM.card_orbits_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_BPL

/-- info: 'ColumnarGSets.Instances.JAM.card_orbits_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_BU

/-- info: 'ColumnarGSets.Instances.JAM.card_orbits_BBU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_BBU

/-- info: 'ColumnarGSets.Instances.JAM.card_orbits_opt5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_opt5

/-- info: 'ColumnarGSets.Instances.JAM.card_orbits_opt6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_opt6

/-- info: 'ColumnarGSets.Instances.JAM.card_orbits_opt7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_opt7

/-- info: 'ColumnarGSets.Instances.JAM.card_orbits_opt8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_opt8

/-- info: 'ColumnarGSets.Instances.JAM.prop_5_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_5_10

/-! ## The square cell -/

/-- info: 'ColumnarGSets.Instances.Square.square_cols_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.square_cols_not_complete

/-- info: 'ColumnarGSets.Instances.Square.diag_not_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.diag_not_adj

/-- info: 'ColumnarGSets.Instances.Square.orbits_adjP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.orbits_adjP

/-- info: 'ColumnarGSets.Instances.Square.orbits_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.orbits_diagB

/-- info: 'ColumnarGSets.Instances.Square.orbits_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.orbits_diagP

/-- info: 'ColumnarGSets.Instances.Square.orbits_adjB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.orbits_adjB

/-- info: 'ColumnarGSets.Instances.Square.not_rowsEquiv_adjP_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.not_rowsEquiv_adjP_diagB

/-- info: 'ColumnarGSets.Instances.Square.not_chainsEquiv_adjP_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.not_chainsEquiv_adjP_diagB

/-! ## The rectangular cell -/

/-- info: 'ColumnarGSets.Instances.Rectangle.rect_cols_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.rect_cols_not_complete

/-- info: 'ColumnarGSets.Instances.Rectangle.short_not_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.short_not_long

/-- info: 'ColumnarGSets.Instances.Rectangle.profile_longP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.profile_longP

/-- info: 'ColumnarGSets.Instances.Rectangle.profile_shortP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.profile_shortP

/-- info: 'ColumnarGSets.Instances.Rectangle.profile_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.profile_diagP

/-- info: 'ColumnarGSets.Instances.Rectangle.profile_longB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.profile_longB

/-- info: 'ColumnarGSets.Instances.Rectangle.profile_shortB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.profile_shortB

/-- info: 'ColumnarGSets.Instances.Rectangle.profile_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.profile_diagB

/-- info: 'ColumnarGSets.Instances.Rectangle.orbits_rectP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.orbits_rectP

/-- info: 'ColumnarGSets.Instances.Rectangle.orbits_rectB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.orbits_rectB

/-- info: 'ColumnarGSets.Instances.Rectangle.not_chainsEquiv_longP_shortP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.not_chainsEquiv_longP_shortP

/-- info: 'ColumnarGSets.Instances.Rectangle.not_chainsEquiv_longP_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.not_chainsEquiv_longP_diagP

/-- info: 'ColumnarGSets.Instances.Rectangle.not_chainsEquiv_shortP_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.not_chainsEquiv_shortP_diagP

/-- info: 'ColumnarGSets.Instances.Rectangle.chainsEquiv_longB_shortB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.chainsEquiv_longB_shortB_iff

/-- info: 'ColumnarGSets.Instances.Rectangle.chainsEquiv_longB_diagB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.chainsEquiv_longB_diagB_iff

/-- info: 'ColumnarGSets.Instances.Rectangle.chainsEquiv_shortB_diagB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.chainsEquiv_shortB_diagB_iff

/-- info: 'ColumnarGSets.Instances.JAM.marks_PL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.marks_PL

/-- info: 'ColumnarGSets.Instances.JAM.marks_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.marks_BPL

/-- info: 'ColumnarGSets.Instances.JAM.marks_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.marks_BU

/-- info: 'ColumnarGSets.Instances.JAM.marks_BBU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.marks_BBU

/-- info: 'ColumnarGSets.Instances.JAM.marks_opt5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.marks_opt5

/-- info: 'ColumnarGSets.Instances.JAM.marks_opt6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.marks_opt6

/-- info: 'ColumnarGSets.Instances.JAM.marks_opt7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.marks_opt7

/-- info: 'ColumnarGSets.Instances.JAM.marks_opt8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.marks_opt8

/-- info: 'ColumnarGSets.Instances.JAM.opt5_equiv_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.opt5_equiv_BPL

/-- info: 'ColumnarGSets.Instances.JAM.opt6_equiv_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.opt6_equiv_BU

/-- info: 'ColumnarGSets.Instances.JAM.opt7_equiv_opt8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.opt7_equiv_opt8

/-- info: 'ColumnarGSets.Burnside.marksTable_eq_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Burnside.marksTable_eq_expected

/-- info: 'ColumnarGSets.Instances.JAM.subgroup_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.subgroup_classification

/-- info: 'ColumnarGSets.Instances.JAM.classification_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.classification_unique

/-- info: 'ColumnarGSets.Instances.JAM.BBU_equiv_opt7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.BBU_equiv_opt7

/-- info: 'ColumnarGSets.Instances.JAM.marks_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.marks_system

/-- info: 'ColumnarGSets.Instances.JAM.usci_PL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.usci_PL

/-- info: 'ColumnarGSets.Instances.JAM.usci_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.usci_BPL

/-- info: 'ColumnarGSets.Instances.JAM.usci_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.usci_BU

/-- info: 'ColumnarGSets.Instances.JAM.usci_BBU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.usci_BBU

/-- info: 'ColumnarGSets.Instances.JAM.usci_opt5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.usci_opt5

/-- info: 'ColumnarGSets.Instances.JAM.usci_opt6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.usci_opt6

/-- info: 'ColumnarGSets.Instances.JAM.usci_opt7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.usci_opt7

/-- info: 'ColumnarGSets.Instances.JAM.usci_opt8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.usci_opt8

/-- info: 'ColumnarGSets.Instances.Square.card_subgroups_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.card_subgroups_sq

/-- info: 'ColumnarGSets.Instances.Square.sq_subgroup_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.sq_subgroup_classification

/-- info: 'ColumnarGSets.Instances.Square.sq_classification_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.sq_classification_unique

/-- info: 'ColumnarGSets.Instances.Square.mark_sqModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Square.mark_sqModel

/-- info: 'ColumnarGSets.Instances.Rectangle.card_subgroups_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.card_subgroups_rect

/-- info: 'ColumnarGSets.Instances.Rectangle.rect_subgroup_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.rect_subgroup_classification

/-- info: 'ColumnarGSets.Instances.Rectangle.rect_classification_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.rect_classification_unique

/-- info: 'ColumnarGSets.Instances.Rectangle.rect_marks_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.rect_marks_system

/-- info: 'ColumnarGSets.Instances.Rectangle.types_longP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.types_longP

/-- info: 'ColumnarGSets.Instances.Rectangle.types_shortP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.types_shortP

/-- info: 'ColumnarGSets.Instances.Rectangle.types_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.types_diagP

/-- info: 'ColumnarGSets.Instances.Rectangle.types_longB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.types_longB

/-- info: 'ColumnarGSets.Instances.Rectangle.types_shortB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.types_shortB

/-- info: 'ColumnarGSets.Instances.Rectangle.types_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.Rectangle.types_diagB

/-- info: 'ColumnarGSets.Instances.JAM.plRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.plRows_eq

/-- info: 'ColumnarGSets.Instances.JAM.bplRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.bplRows_eq

/-- info: 'ColumnarGSets.Instances.JAM.buRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.buRows_eq

/-- info: 'ColumnarGSets.Instances.JAM.bbuRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.bbuRows_eq

/-- info: 'ColumnarGSets.Instances.JAM.card_plRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.card_plRows

/-- info: 'ColumnarGSets.Instances.JAM.card_bplRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.card_bplRows

/-- info: 'ColumnarGSets.Instances.JAM.card_buRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.card_buRows

/-- info: 'ColumnarGSets.Instances.JAM.card_bbuRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.card_bbuRows

/-- info: 'ColumnarGSets.Instances.JAM.card_opt5Rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.card_opt5Rows

/-- info: 'ColumnarGSets.Instances.JAM.card_opt6Rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.card_opt6Rows

/-- info: 'ColumnarGSets.Instances.JAM.card_opt7Rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.card_opt7Rows

/-- info: 'ColumnarGSets.Instances.JAM.card_opt8Rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.card_opt8Rows

/-- info: 'ColumnarGSets.Instances.JAM.plRows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.plRows_tokens

/-- info: 'ColumnarGSets.Instances.JAM.bplRows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.bplRows_tokens

/-- info: 'ColumnarGSets.Instances.JAM.buRows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.buRows_tokens

/-- info: 'ColumnarGSets.Instances.JAM.bbuRows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.bbuRows_tokens

/-- info: 'ColumnarGSets.Instances.JAM.opt5Rows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.opt5Rows_tokens

/-- info: 'ColumnarGSets.Instances.JAM.opt6Rows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.opt6Rows_tokens

/-- info: 'ColumnarGSets.Instances.JAM.opt7Rows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.opt7Rows_tokens

/-- info: 'ColumnarGSets.Instances.JAM.opt8Rows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.opt8Rows_tokens

/-- info: 'ColumnarGSets.Instances.JAM.opt5Rows_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.opt5Rows_sign

/-- info: 'ColumnarGSets.Instances.JAM.synEquiv_PL_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.synEquiv_PL_iff

/-- info: 'ColumnarGSets.Instances.JAM.synEquiv_BPL_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.synEquiv_BPL_iff

/-- info: 'ColumnarGSets.Instances.JAM.synEquiv_BU_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.synEquiv_BU_iff

/-- info: 'ColumnarGSets.Instances.JAM.synEquiv_BBU_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.synEquiv_BBU_iff

/-- info: 'ColumnarGSets.Instances.JAM.synEquiv_opt5_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.synEquiv_opt5_iff

/-- info: 'ColumnarGSets.Instances.JAM.synEquiv_opt6_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.synEquiv_opt6_iff

/-- info: 'ColumnarGSets.Instances.JAM.synEquiv_opt8_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.synEquiv_opt8_iff

/-- info: 'ColumnarGSets.Instances.JAM.synEquiv_opt7_janus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.synEquiv_opt7_janus

/-- info: 'ColumnarGSets.Instances.JAM.minimal_opt7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.minimal_opt7

/-- info: 'ColumnarGSets.Instances.JAM.sphericity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.sphericity

/-- info: 'ColumnarGSets.Instances.JAM.card_config_fin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.card_config_fin2

/-- info: 'ColumnarGSets.Alphabets.card_height_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Alphabets.card_height_one

/-- info: 'ColumnarGSets.Alphabets.card_height_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Alphabets.card_height_two

/-- info: 'ColumnarGSets.Burnside.card_fixed_PL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Burnside.card_fixed_PL

/-- info: 'ColumnarGSets.Burnside.card_fixed_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Burnside.card_fixed_BPL

/-- info: 'ColumnarGSets.Burnside.card_fixed_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Burnside.card_fixed_BU

/-- info: 'ColumnarGSets.Burnside.card_fixed_BBU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Burnside.card_fixed_BBU

/-- info: 'ColumnarGSets.Burnside.burnsideSumPL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Burnside.burnsideSumPL_eq

/-- info: 'ColumnarGSets.Burnside.burnsideSumBPL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Burnside.burnsideSumBPL_eq

/-- info: 'ColumnarGSets.Burnside.burnsideSumBU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Burnside.burnsideSumBU_eq

/-- info: 'ColumnarGSets.Burnside.burnsideSumBBU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Burnside.burnsideSumBBU_eq

/-- info: 'ColumnarGSets.Instances.JAM.numOrbits_PL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.numOrbits_PL

/-- info: 'ColumnarGSets.Instances.JAM.numOrbits_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.numOrbits_BPL

/-- info: 'ColumnarGSets.Instances.JAM.numOrbits_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.numOrbits_BU

/-- info: 'ColumnarGSets.Instances.JAM.numOrbits_BBU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.numOrbits_BBU

/-- info: 'ColumnarGSets.Instances.JAM.numOrbits_values' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnarGSets.Instances.JAM.numOrbits_values

end ColumnarGSets.Audit
