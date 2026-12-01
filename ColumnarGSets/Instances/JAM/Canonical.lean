module

public import ColumnarGSets.Instances.JAM.Spec
public import ColumnarGSets.Framework.Product

/-!
# JAM canonical forms as corollaries of the framework

The paper's Theorems 3.9 and 3.11 for JAM, obtained from the general
results of `Framework/Canonical.lean` and `Framework/Product.lean` applied
to `jamSpec`.

## Main results

- `JamEquiv a b`: JAM equivalence (paper `def:equiv`), `∃ g, g • a = b`.
- `κ_eq_iff_jamEquiv`: **Theorem 3.9 for JAM**: two chains have the same
  canonical form iff they are `JamEquiv`.
- `κ_eq_min_κP`: **Theorem 3.11 for JAM**:
  `κ a = min (κ_{S₃} a) (κ_{S₃} (v • a))`.

Both hold for any linear order on the tokens and for planar and buckled
options alike.

## References

- Paper §4, Thms 3.9 (`thm:uniqueness`), 3.11 (`thm:kappa_optimal`).
- [ADR-0015](../../../docs/adr/0015-columnar-spec-general-site-group.md).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework

variable {Atom : Type} {o : OptionType} {k : ℕ} [LinearOrder (Token Atom)]

instance : LinearOrder (jamSpec Atom o).A := inferInstanceAs (LinearOrder (Token Atom))

/-- The JAM group `G = S₃ × ℤ/2` of the spec. -/
abbrev Gs (Atom : Type) (o : OptionType) : Type := (jamSpec Atom o).P × (jamSpec Atom o).K

/-- **JAM equivalence** (paper `def:equiv`): `b` is obtained from `a` by a
symmetry of `G = S₃ × ℤ/2`. -/
def JamEquiv (a b : (jamSpec Atom o).Chain k) : Prop := ∃ g : Gs Atom o, g • a = b

/-- **Theorem 3.9 for JAM**, from the framework: the canonical forms of two
chains coincide iff the chains are `JamEquiv`. -/
theorem κ_eq_iff_jamEquiv (a b : (jamSpec Atom o).Chain k) :
    κ (Gs Atom o) a = κ (Gs Atom o) b ↔ JamEquiv a b :=
  ColumnarSpec.κ_eq_iff a b

/-- **Theorem 3.11 for JAM**, from the framework: the canonical form is
the smaller of the `S₃`-canonical forms of `a` and of `v • a`. -/
theorem κ_eq_min_κP (a : (jamSpec Atom o).Chain k) :
    κ (Gs Atom o) a =
      min (κP (jamSpec Atom o).P (jamSpec Atom o).K a)
        (κP (jamSpec Atom o).P (jamSpec Atom o).K (((1, Z2.v) : Gs Atom o) • a)) := by
  rw [ColumnarSpec.κ_eq_inf'_κP]
  erw [Z2.inf'_eq_min]
  congr 1
  exact congrArg _ (one_smul (Gs Atom o) a)

end ColumnarGSets.Instances.JAM
