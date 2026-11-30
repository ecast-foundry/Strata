module

public import ColumnarGSets.Instances.JAM.Spec
public import ColumnarGSets.Framework.Product
public import ColumnarGSets.Equivalence

/-!
# JAM canonical forms as corollaries of the framework

The paper's Theorems 3.9 and 3.11 for JAM, obtained from the general
results of `Framework/Canonical.lean` and `Framework/Product.lean` applied
to `jamSpec`. The legacy proofs (`Canonical.lean`, `KappaOptimal.lean`)
are no longer needed for these statements.

## Main results

- `κ_eq_iff_jamEquiv`: **Theorem 3.9 for JAM**: two chains have the same
  canonical form iff their legacy images are `JamEquiv` (via
  `toLegacy_smul`).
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

omit [LinearOrder (Token Atom)] in
/-- `JamEquiv` of the legacy images is the orbit relation of the
framework action. -/
lemma jamEquiv_toLegacy_iff (a b : (jamSpec Atom o).Chain k) :
    JamEquiv o (toLegacy a) (toLegacy b) ↔ ∃ g : Gs Atom o, g • a = b :=
  ⟨fun ⟨g, hg⟩ => ⟨g, toLegacy.injective ((toLegacy_smul g a).trans hg)⟩,
   fun ⟨g, hg⟩ => ⟨g, by rw [← hg]; exact (toLegacy_smul g a).symm⟩⟩

/-- **Theorem 3.9 for JAM**, from the framework: the canonical forms of two
chains coincide iff the chains are `JamEquiv` (legacy definition, paper
`def:equiv`). -/
theorem κ_eq_iff_jamEquiv (a b : (jamSpec Atom o).Chain k) :
    κ (Gs Atom o) a = κ (Gs Atom o) b ↔ JamEquiv o (toLegacy a) (toLegacy b) := by
  rw [ColumnarSpec.κ_eq_iff, jamEquiv_toLegacy_iff]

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
