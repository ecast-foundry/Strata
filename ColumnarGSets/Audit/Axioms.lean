module

public import ColumnarGSets.Instances.JAM.Enumeration
public import ColumnarGSets.Instances.JAM.Extended
public import ColumnarGSets.Instances.JAM.Dichotomy

/-!
# Audit: the main theorems use only the standard axioms

Theorem 5.7 (the eight JAM options, every `n ≥ 2`) and Proposition 5.10
depend only on `propext`, `Classical.choice` and `Quot.sound`: no
`native_decide` (whose axiom `Lean.ofReduceBool` trusts the compiler). The
finite data they need (the profiles, the row counts) are computed on the
group with `orbitFix` and checked by the kernel (`decide +kernel`).

Each check below fails the build if the axioms of its theorem change.
`native_decide` is still used elsewhere for large finite checks (subgroup
classifications, tables of marks), where the kernel would be too slow.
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

end ColumnarGSets.Audit
