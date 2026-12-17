module

public import Strata.Instances.JAM.Enumeration
public import Strata.Instances.JAM.Extended
public import Strata.Instances.JAM.Dichotomy
public import Strata.Instances.JAM.ChainMarks
public import Strata.Instances.JAM.Isomorphisms
public import Strata.Instances.JAM.ClosedForms
public import Strata.Instances.JAM.Marks
public import Strata.Alphabets.VerticalSlots
public import Strata.Instances.JAM.Chirality
public import Strata.Instances.JAM.Slots
public import Strata.Instances.JAM.Minimal
public import Strata.Instances.JAM.OrbitTypes
public import Strata.Instances.Square.Subgroups
public import Strata.Instances.Rectangle.OrbitTypes
public import Strata.Instances.Square.NonIso
public import Strata.Instances.Rectangle.NonIso
public import Strata.Framework.Restrict
public import Strata.Instances.PbO.Stacks
public import Strata.Instances.PbO.Chirality
public import Strata.Instances.PbO.OrbitTypes
public import Strata.Instances.Rectangle.Chirality
public import Strata.Instances.PbO.Lateral
public import Strata.Instances.PbO.LayerGroup
public import Strata.Instances.PbO.Substrate
public import Strata.Instances.PbO.Twist
public import Strata.Instances.PbO.Heterostacks
public import Strata.Instances.JAM.TMD
public import Strata.Instances.PbO.SubstrateStacks
public import Strata.Instances.ClosePacked.Stacks
public import Strata.Instances.ClosePacked.Polytypes
public import Strata.Instances.ClosePacked.Hetero
public import Strata.Instances.Square.Twist
public import Strata.Instances.Rectangle.Twist
public import Strata.Instances.JAM.NoTwist
public import Strata.Framework.Polya
public import Strata.Instances.JAM.Heterostacks

/-!
# Audit: the main theorems use only the standard axioms

The Closed-Form Theorem (the eight JAM options, every `n ≥ 2`), the BPL/BU Dichotomy, the
marks of the ten subgroups `Uᵢ` on `X_n` for the eight JAM options (every
`n`), the isomorphisms opt5 ≅ BPL, opt6 ≅ BU, opt7 ≅ opt8 ≅ BBU, the
classification of the subgroups of `S₃ × ℤ/2`, `D₄ × ℤ/2` and `D₂ × ℤ/2`
with their tables of marks, the orbit types (USCI-CF exponents) of JAM and
of the rectangular cell, and the results on the square and rectangular
cells (orbit counts for every `n`, failure of the Column Theorem, the
(non-)isomorphisms between options) depend only on `propext`,
`Classical.choice` and `Quot.sound`: no `native_decide` (whose axiom
`Lean.ofReduceBool` trusts the compiler).

The finite data they need are checked by the kernel (`decide +kernel`):
row counts and row marks on the group (`orbitFix`, `orbitMark`),
subgroup classifications and tables of marks on
Cayley models with bit masks (`Framework/SubgroupLattice.lean`).

Each check below fails the build if the axioms of its theorem change.
No module of the library uses `native_decide` any more (since
2026-12-01): every finite check is a kernel decision. The numerical values
of the Fixed-Point Table and of the number of configurations are corollaries of the
general counts (`card_fixed_*`, `numOrbits_*`).
-/

namespace Strata.Audit

open Strata.Instances.JAM

/-- info: 'Strata.Framework.κList_eq_κ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.κList_eq_κ

/-- info: 'Strata.Instances.JAM.card_orbits_BPL_eq_BU_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_BPL_eq_BU_twist

/-- info: 'Strata.Instances.JAM.card_orbits_PL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_PL

/-- info: 'Strata.Instances.JAM.card_orbits_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_BPL

/-- info: 'Strata.Instances.JAM.card_orbits_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_BU

/-- info: 'Strata.Instances.JAM.card_orbits_BBU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_BBU

/-- info: 'Strata.Instances.JAM.card_orbits_opt5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_opt5

/-- info: 'Strata.Instances.JAM.card_orbits_opt6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_opt6

/-- info: 'Strata.Instances.JAM.card_orbits_opt7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_opt7

/-- info: 'Strata.Instances.JAM.card_orbits_opt8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_orbits_opt8

/-- info: 'Strata.Instances.JAM.bpl_bu_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bpl_bu_dichotomy

/-! ## The square cell -/

/-- info: 'Strata.Instances.Square.square_cols_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.square_cols_not_complete

/-- info: 'Strata.Instances.Square.diag_not_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.diag_not_adj

/-- info: 'Strata.Instances.Square.orbits_adjP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.orbits_adjP

/-- info: 'Strata.Instances.Square.orbits_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.orbits_diagB

/-- info: 'Strata.Instances.Square.orbits_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.orbits_diagP

/-- info: 'Strata.Instances.Square.orbits_adjB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.orbits_adjB

/-- info: 'Strata.Instances.Square.not_rowsEquiv_adjP_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.not_rowsEquiv_adjP_diagB

/-- info: 'Strata.Instances.Square.not_chainsEquiv_adjP_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.not_chainsEquiv_adjP_diagB

/-! ## The rectangular cell -/

/-- info: 'Strata.Instances.Rectangle.rect_cols_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.rect_cols_not_complete

/-- info: 'Strata.Instances.Rectangle.short_not_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.short_not_long

/-- info: 'Strata.Instances.Rectangle.profile_longP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.profile_longP

/-- info: 'Strata.Instances.Rectangle.profile_shortP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.profile_shortP

/-- info: 'Strata.Instances.Rectangle.profile_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.profile_diagP

/-- info: 'Strata.Instances.Rectangle.profile_longB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.profile_longB

/-- info: 'Strata.Instances.Rectangle.profile_shortB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.profile_shortB

/-- info: 'Strata.Instances.Rectangle.profile_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.profile_diagB

/-- info: 'Strata.Instances.Rectangle.orbits_rectP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.orbits_rectP

/-- info: 'Strata.Instances.Rectangle.orbits_rectB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.orbits_rectB

/-- info: 'Strata.Instances.Rectangle.not_chainsEquiv_longP_shortP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.not_chainsEquiv_longP_shortP

/-- info: 'Strata.Instances.Rectangle.not_chainsEquiv_longP_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.not_chainsEquiv_longP_diagP

/-- info: 'Strata.Instances.Rectangle.not_chainsEquiv_shortP_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.not_chainsEquiv_shortP_diagP

/-- info: 'Strata.Instances.Rectangle.chainsEquiv_longB_shortB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.chainsEquiv_longB_shortB_iff

/-- info: 'Strata.Instances.Rectangle.chainsEquiv_longB_diagB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.chainsEquiv_longB_diagB_iff

/-- info: 'Strata.Instances.Rectangle.chainsEquiv_shortB_diagB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.chainsEquiv_shortB_diagB_iff

/-- info: 'Strata.Instances.JAM.marks_PL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.marks_PL

/-- info: 'Strata.Instances.JAM.marks_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.marks_BPL

/-- info: 'Strata.Instances.JAM.marks_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.marks_BU

/-- info: 'Strata.Instances.JAM.marks_BBU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.marks_BBU

/-- info: 'Strata.Instances.JAM.marks_opt5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.marks_opt5

/-- info: 'Strata.Instances.JAM.marks_opt6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.marks_opt6

/-- info: 'Strata.Instances.JAM.marks_opt7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.marks_opt7

/-- info: 'Strata.Instances.JAM.marks_opt8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.marks_opt8

/-- info: 'Strata.Instances.JAM.opt5_equiv_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.opt5_equiv_BPL

/-- info: 'Strata.Instances.JAM.opt6_equiv_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.opt6_equiv_BU

/-- info: 'Strata.Instances.JAM.opt7_equiv_opt8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.opt7_equiv_opt8

/-- info: 'Strata.Burnside.marksTable_eq_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Burnside.marksTable_eq_expected

/-- info: 'Strata.Instances.JAM.subgroup_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.subgroup_classification

/-- info: 'Strata.Instances.JAM.classification_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.classification_unique

/-- info: 'Strata.Instances.JAM.BBU_equiv_opt7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.BBU_equiv_opt7

/-- info: 'Strata.Instances.JAM.marks_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.marks_system

/-- info: 'Strata.Instances.JAM.usci_PL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.usci_PL

/-- info: 'Strata.Instances.JAM.usci_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.usci_BPL

/-- info: 'Strata.Instances.JAM.usci_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.usci_BU

/-- info: 'Strata.Instances.JAM.usci_BBU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.usci_BBU

/-- info: 'Strata.Instances.JAM.usci_opt5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.usci_opt5

/-- info: 'Strata.Instances.JAM.usci_opt6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.usci_opt6

/-- info: 'Strata.Instances.JAM.usci_opt7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.usci_opt7

/-- info: 'Strata.Instances.JAM.usci_opt8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.usci_opt8

/-- info: 'Strata.Instances.Square.card_subgroups_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.card_subgroups_sq

/-- info: 'Strata.Instances.Square.sq_subgroup_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.sq_subgroup_classification

/-- info: 'Strata.Instances.Square.sq_classification_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.sq_classification_unique

/-- info: 'Strata.Instances.Square.mark_sqModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Square.mark_sqModel

/-- info: 'Strata.Instances.Rectangle.card_subgroups_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.card_subgroups_rect

/-- info: 'Strata.Instances.Rectangle.rect_subgroup_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.rect_subgroup_classification

/-- info: 'Strata.Instances.Rectangle.rect_classification_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.rect_classification_unique

/-- info: 'Strata.Instances.Rectangle.rect_marks_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.rect_marks_system

/-- info: 'Strata.Instances.Rectangle.types_longP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.types_longP

/-- info: 'Strata.Instances.Rectangle.types_shortP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.types_shortP

/-- info: 'Strata.Instances.Rectangle.types_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.types_diagP

/-- info: 'Strata.Instances.Rectangle.types_longB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.types_longB

/-- info: 'Strata.Instances.Rectangle.types_shortB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.types_shortB

/-- info: 'Strata.Instances.Rectangle.types_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.Rectangle.types_diagB

/-- info: 'Strata.Instances.JAM.plRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.plRows_eq

/-- info: 'Strata.Instances.JAM.bplRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.bplRows_eq

/-- info: 'Strata.Instances.JAM.buRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.buRows_eq

/-- info: 'Strata.Instances.JAM.bbuRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.bbuRows_eq

/-- info: 'Strata.Instances.JAM.card_plRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_plRows

/-- info: 'Strata.Instances.JAM.card_bplRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_bplRows

/-- info: 'Strata.Instances.JAM.card_buRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_buRows

/-- info: 'Strata.Instances.JAM.card_bbuRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_bbuRows

/-- info: 'Strata.Instances.JAM.card_opt5Rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_opt5Rows

/-- info: 'Strata.Instances.JAM.card_opt6Rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_opt6Rows

/-- info: 'Strata.Instances.JAM.card_opt7Rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_opt7Rows

/-- info: 'Strata.Instances.JAM.card_opt8Rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_opt8Rows

/-- info: 'Strata.Instances.JAM.plRows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.plRows_tokens

/-- info: 'Strata.Instances.JAM.bplRows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.bplRows_tokens

/-- info: 'Strata.Instances.JAM.buRows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.buRows_tokens

/-- info: 'Strata.Instances.JAM.bbuRows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.bbuRows_tokens

/-- info: 'Strata.Instances.JAM.opt5Rows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.opt5Rows_tokens

/-- info: 'Strata.Instances.JAM.opt6Rows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.opt6Rows_tokens

/-- info: 'Strata.Instances.JAM.opt7Rows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.opt7Rows_tokens

/-- info: 'Strata.Instances.JAM.opt8Rows_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.opt8Rows_tokens

/-- info: 'Strata.Instances.JAM.opt5Rows_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.opt5Rows_sign

/-- info: 'Strata.Instances.JAM.synEquiv_PL_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.synEquiv_PL_iff

/-- info: 'Strata.Instances.JAM.synEquiv_BPL_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.synEquiv_BPL_iff

/-- info: 'Strata.Instances.JAM.synEquiv_BU_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.synEquiv_BU_iff

/-- info: 'Strata.Instances.JAM.synEquiv_BBU_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.synEquiv_BBU_iff

/-- info: 'Strata.Instances.JAM.synEquiv_opt5_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.synEquiv_opt5_iff

/-- info: 'Strata.Instances.JAM.synEquiv_opt6_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.synEquiv_opt6_iff

/-- info: 'Strata.Instances.JAM.synEquiv_opt8_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.synEquiv_opt8_iff

/-- info: 'Strata.Instances.JAM.synEquiv_opt7_janus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.synEquiv_opt7_janus

/-- info: 'Strata.Instances.JAM.minimal_opt7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.minimal_opt7

/-- info: 'Strata.Instances.JAM.sphericity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.sphericity

/-- info: 'Strata.Instances.JAM.card_config_fin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_config_fin2

/-- info: 'Strata.Alphabets.card_height_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Alphabets.card_height_one

/-- info: 'Strata.Alphabets.card_height_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Alphabets.card_height_two

/-- info: 'Strata.Instances.JAM.card_fixed_PL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_fixed_PL

/-- info: 'Strata.Instances.JAM.card_fixed_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_fixed_BPL

/-- info: 'Strata.Instances.JAM.card_fixed_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_fixed_BU

/-- info: 'Strata.Instances.JAM.card_fixed_BBU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.card_fixed_BBU

/-- info: 'Strata.Burnside.burnsideSumPL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Burnside.burnsideSumPL_eq

/-- info: 'Strata.Burnside.burnsideSumBPL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Burnside.burnsideSumBPL_eq

/-- info: 'Strata.Burnside.burnsideSumBU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Burnside.burnsideSumBU_eq

/-- info: 'Strata.Burnside.burnsideSumBBU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Burnside.burnsideSumBBU_eq

/-- info: 'Strata.Instances.JAM.numOrbits_PL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.numOrbits_PL

/-- info: 'Strata.Instances.JAM.numOrbits_BPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.numOrbits_BPL

/-- info: 'Strata.Instances.JAM.numOrbits_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.numOrbits_BU

/-- info: 'Strata.Instances.JAM.numOrbits_BBU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.numOrbits_BBU

/-- info: 'Strata.Instances.JAM.numOrbits_values' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Strata.Instances.JAM.numOrbits_values

/-! ## One group `G` (ADR-0016): the general Product, Column and flip results -/

/-- info: 'Strata.Framework.κ_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.κ_sub

/-- info: 'Strata.Framework.ColumnarSpec.equiv_iff_cols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.ColumnarSpec.equiv_iff_cols

/-- info: 'Strata.Framework.ColumnarSpec.burnside_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.ColumnarSpec.burnside_flip

/-- info: 'Strata.Framework.ColumnarSpec.burnside_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.ColumnarSpec.burnside_profile

/-- info: 'Strata.Framework.ColumnarSpec.κ_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.ColumnarSpec.κ_eq_iff

/-- info: 'Strata.Alphabets.synEquiv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Alphabets.synEquiv_smul

/-- info: 'Strata.Framework.RowSystem.card_orbits_le_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.RowSystem.card_orbits_le_restrict

/-- info: 'Strata.Instances.PbO.card_orbits_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.card_orbits_vertical

/-- info: 'Strata.Instances.PbO.orbits_fese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.orbits_fese

/-- info: 'Strata.Instances.PbO.orbits_janus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.orbits_janus

/-- info: 'Strata.Framework.ColumnarSpec.achiral_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.ColumnarSpec.achiral_of_profile

/-- info: 'Strata.Instances.Square.achiral_adjP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.Square.achiral_adjP

/-- info: 'Strata.Instances.Square.achiral_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.Square.achiral_diagP

/-- info: 'Strata.Instances.Square.achiral_adjB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.Square.achiral_adjB

/-- info: 'Strata.Instances.Square.achiral_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.Square.achiral_diagB

/-- info: 'Strata.Instances.Rectangle.achiral_rectP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.Rectangle.achiral_rectP

/-- info: 'Strata.Instances.Rectangle.achiral_rectB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.Rectangle.achiral_rectB

/-- info: 'Strata.Instances.PbO.achiral_fese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.achiral_fese

/-- info: 'Strata.Instances.PbO.orbits_fete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.orbits_fete

/-- info: 'Strata.Instances.PbO.achiral_fete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.achiral_fete

/-- info: 'Strata.Instances.PbO.achiral_janus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.achiral_janus

/-- info: 'Strata.Instances.PbO.achiral_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.achiral_polar

/-- info: 'Strata.Instances.PbO.achiral_antipolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.achiral_antipolar

/-- info: 'Strata.Instances.PbO.achiral_fese_eq_adjP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.achiral_fese_eq_adjP

/-- info: 'Strata.Instances.PbO.achiral_janus_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.achiral_janus_odd

/-- info: 'Strata.Framework.RowSystem.card_orbits_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.RowSystem.card_orbits_map

/-- info: 'Strata.Instances.PbO.card_orbits_vertRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.card_orbits_vertRows

/-- info: 'Strata.Instances.PbO.orbits_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.orbits_polar

/-- info: 'Strata.Instances.PbO.orbits_antipolar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.orbits_antipolar_eq

/-- info: 'Strata.Instances.PbO.polar_not_antipolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.polar_not_antipolar

/-- info: 'Strata.Instances.PbO.orbits_fese_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.orbits_fese_layer

/-- info: 'Strata.Instances.PbO.orbits_janus_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.orbits_janus_layer

/-- info: 'Strata.Instances.PbO.orbits_fese_layer_eq_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.orbits_fese_layer_eq_succ

/-- info: 'Strata.Framework.card_orbits_prod_eq_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.card_orbits_prod_eq_stabilizer

/-- info: 'Strata.Instances.PbO.orbits_fese_layer_eq_substrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.orbits_fese_layer_eq_substrate

/-- info: 'Strata.Instances.PbO.not_equiv_substrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.not_equiv_substrate

/-- info: 'Strata.Framework.ColumnarSpec.card_orbits_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.ColumnarSpec.card_orbits_twist

/-- info: 'Strata.Instances.PbO.not_equiv_polar_antipolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.not_equiv_polar_antipolar

/-- info: 'Strata.Instances.PbO.orbits_antipolar_eq'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.orbits_antipolar_eq'

/-- info: 'Strata.Instances.Square.orbits_adjP_eq_diagB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.Square.orbits_adjP_eq_diagB

/-- info: 'Strata.Instances.Rectangle.orbits_shortP_eq_diagP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.Rectangle.orbits_shortP_eq_diagP

/-- info: 'Strata.Instances.Rectangle.orbits_longB_eq_shortB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.Rectangle.orbits_longB_eq_shortB

/-- info: 'Strata.Instances.JAM.no_twist_BPL_BU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.no_twist_BPL_BU

/-! The bridge to Pólya–de Bruijn (ADR-0018). -/

/-- info: 'Strata.Framework.PowerSpec.card_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.PowerSpec.card_fixed

/-- info: 'Strata.Framework.PowerSpec.card_fixed_of_col_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.PowerSpec.card_fixed_of_col_eq_one

/-- info: 'Strata.Framework.PowerSpec.burnside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.PowerSpec.burnside

/-- info: 'Strata.Framework.ColumnarSpec.card_orbits_toPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.ColumnarSpec.card_orbits_toPower

/-- info: 'Strata.Framework.RowSystem.card_orbits_toPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.RowSystem.card_orbits_toPower

/-- info: 'Strata.Framework.RowSystem.burnside_cycles_via_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.RowSystem.burnside_cycles_via_power

/-! Counting by content (ADR-0018, phase 2). -/

/-- info: 'Strata.Framework.sum_fixed_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.sum_fixed_weight

/-- info: 'Strata.Framework.PowerSpec.sum_fixed_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.PowerSpec.sum_fixed_content

/-- info: 'Strata.Framework.PowerSpec.content_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.PowerSpec.content_poly

/-- info: 'Strata.Framework.PowerSpec.coeff_content_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.PowerSpec.coeff_content_poly

/-- info: 'Strata.Instances.JAM.heteroPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.heteroPoly

/-- info: 'Strata.Instances.JAM.heteroPoly_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.heteroPoly_two

/-- info: 'Strata.Instances.JAM.heteroPoly_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.heteroPoly_three

/-- info: 'Strata.Instances.JAM.hetero_no_janus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.hetero_no_janus

/-- info: 'Strata.Framework.ColumnarSpec.card_mul_twoGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.ColumnarSpec.card_mul_twoGen

/-- info: 'Strata.Instances.JAM.tmdPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.tmdPoly

/-- info: 'Strata.Instances.JAM.tmdPoly_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.tmdPoly_two

/-- info: 'Strata.Instances.JAM.tmdPoly_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.tmdPoly_three

/-- info: 'Strata.Instances.JAM.tmd_no_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.tmd_no_w

/-- info: 'Strata.Instances.JAM.jam_isFlip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.jam_isFlip

/-- info: 'Strata.Instances.PbO.feTePoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.feTePoly

/-- info: 'Strata.Instances.PbO.feTePoly_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.feTePoly_two

/-- info: 'Strata.Instances.PbO.feTePoly_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.feTePoly_three

/-- info: 'Strata.Instances.PbO.fete_no_te' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.fete_no_te

/-- info: 'Strata.Instances.PbO.seTePoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.seTePoly

/-- info: 'Strata.Instances.PbO.seTePoly_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.seTePoly_two

/-- info: 'Strata.Instances.PbO.seTePoly_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.seTePoly_three

/-- info: 'Strata.Framework.prod_weight_eq_prod_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.prod_weight_eq_prod_cycles

/-- info: 'Strata.Framework.PowerSpec.sum_fixed_weight_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.PowerSpec.sum_fixed_weight_pow

/-- info: 'Strata.Framework.PowerSpec.polya_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.PowerSpec.polya_weight

/-- info: 'Strata.Framework.PowerSpec.kinds_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.PowerSpec.kinds_poly

/-- info: 'Strata.Framework.PowerSpec.coeff_kinds_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.PowerSpec.coeff_kinds_poly

/-- info: 'Strata.Framework.ColumnarSpec.card_mul_kGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.ColumnarSpec.card_mul_kGen

/-- info: 'Strata.Instances.JAM.tmd4Poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.tmd4Poly

/-- info: 'Strata.Instances.JAM.tmd4Poly_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.JAM.tmd4Poly_two

/-- info: 'Strata.Framework.ColumnarSpec.card_mul_subGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.ColumnarSpec.card_mul_subGen

/-- info: 'Strata.Instances.PbO.subFeTePoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.subFeTePoly

/-- info: 'Strata.Instances.PbO.subFeTePoly_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.subFeTePoly_one

/-- info: 'Strata.Instances.PbO.subFeTePoly_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.subFeTePoly_two

/-- info: 'Strata.Instances.PbO.bulkPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.bulkPoly

/-- info: 'Strata.Instances.PbO.bulkPoly_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.bulkPoly_one

/-- info: 'Strata.Instances.PbO.bulkPoly_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.bulkPoly_two

/-- info: 'Strata.Framework.RowSystem.burnside_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.RowSystem.burnside_adj

/-- info: 'Strata.Framework.RowSystem.card_fixed_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.RowSystem.card_fixed_ne

/-- info: 'Strata.Framework.FlipSpec.burnside_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.FlipSpec.burnside_ne

/-- info: 'Strata.Instances.ClosePacked.cp_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.cp_profile

/-- info: 'Strata.Instances.ClosePacked.cp_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.cp_count

/-- info: 'Strata.Instances.ClosePacked.cp_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.cp_values

/-- info: 'Strata.Framework.burnside_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.burnside_periodic

/-- info: 'Strata.Framework.card_fixed_rot_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.card_fixed_rot_ne

/-- info: 'Strata.Framework.card_fixed_refl_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.card_fixed_refl_ne

/-- info: 'Strata.Framework.burnside_periodic_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.burnside_periodic_ne

/-- info: 'Strata.Instances.ClosePacked.cpPoly_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.cpPoly_values

/-- info: 'Strata.Instances.ClosePacked.cpPoly_eq_sum_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.cpPoly_eq_sum_primitive

/-- info: 'Strata.Instances.ClosePacked.polarPoly_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.polarPoly_values

/-- info: 'Strata.Instances.ClosePacked.polarPoly_eq_sum_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.polarPoly_eq_sum_primitive

/-- info: 'Strata.Instances.ClosePacked.cpPoly_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.cpPoly_closed

/-- info: 'Strata.Instances.ClosePacked.polarPoly_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.polarPoly_closed

/-- info: 'Strata.Instances.ClosePacked.cpPoly_polarPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.cpPoly_polarPoly

/-- info: 'Strata.Framework.hetero_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.hetero_poly

/-- info: 'Strata.Framework.coeff_heteroGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.coeff_heteroGen

/-- info: 'Strata.Framework.hetero_adj_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.hetero_adj_poly

/-- info: 'Strata.Framework.hetero_periodic_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.hetero_periodic_poly

/-- info: 'Strata.Framework.card_refl_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Framework.card_refl_fixed

/-- info: 'Strata.Instances.ClosePacked.cpHetero_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.cpHetero_open

/-- info: 'Strata.Instances.ClosePacked.cpPolyHetero_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.cpPolyHetero_closed

/-- info: 'Strata.Instances.ClosePacked.polarPolyHetero_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.ClosePacked.polarPolyHetero_closed

/-- info: 'Strata.Alphabets.card_type_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Alphabets.card_type_comap

/-- info: 'Strata.Instances.PbO.types_fese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.types_fese

/-- info: 'Strata.Instances.PbO.types_janus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.types_janus

/-- info: 'Strata.Instances.PbO.types_janus_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.types_janus_odd

/-- info: 'Strata.Instances.PbO.vMult_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strata.Instances.PbO.vMult_eq

end Strata.Audit
