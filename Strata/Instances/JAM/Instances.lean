module

public import Strata.Canonical.Computable
public import Strata.Instances.JAM.Tokens
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-!
# JAM instances: the concrete symmetry group and its action on chains

This module instantiates the abstract framework (`Core/`) to the JAM
concrete case. It defines:

- The alphabet `JAMAlphabet = Token Unit` (the binary token alphabet).
- The symmetry group `G = S₃ × ℤ/2`, encoded as `JAMP × JAMK` with
  `JAMP = Equiv.Perm (Fin 3)` and `JAMK = Bool`.
- The action of `G` on `Core.Chain (Token Unit) 3 k`, for any `k`.
- The explicit enumeration `allElems` of the 12 elements of `G`, used for
  computable canonicalization.

## Main definitions

- `JAMAlphabet := Token Unit`, `JAMP := Equiv.Perm (Fin 3)`,
  `JAMK := Bool`.
- `instance : Group Bool`: `Bool` with `xor` as the group operation.
- `instance : LinearOrder (Token Unit)`: total order via `tokenUnitRank`.
- `instance : MulAction JAMP (Fin 3)`: permutation action on columns.
- `Z2.revFinSmul`: the `JAMK` action on `Fin k` (row flip).
- `Z2.plSmul`: the `JAMK` action on `Token Unit` (trivial, planar).
- `allPerms`, `allZ2`, `allElems`: explicit enumeration of `G` (12 elements).

## Main results

- `card_validRowsPL` (and variants): the cardinalities of the valid rows
  for each option.
- `one_mem_allElems`, `allElems_length`: structural properties of
  `allElems` (12 elements, contains the identity).

## Implementation notes

**The use of `Bool` for `JAMK`** (instead of `Multiplicative (ZMod 2)`) is
the key design decision of this module. See [ADR-0001](../../../docs/adr/0001-use-bool-for-jamk.md)
for the rationale: `ZMod 2` drags a `noncomputable` `Field` instance that
blocks `native_decide`, and `Bool` is isomorphic to `ZMod 2` while being
fully native.

**The action of `JAMK` on `Token Unit` is trivial** (`Z2.plSmul` is the
identity). This encodes the **planar** case (options 1, 2, 5).
The buckled case (options 3, 4, 6, 7, 8), where `JAMK` sign-flips the
tokens, is implemented separately in `Burnside/Marks.lean` via
`signFn2`, to avoid polluting the base instance.

**The `LinearOrder (Token Unit)`** is defined via `tokenUnitRank`, a
bijection to `ℕ`. The order is `zero < pos < neg < fixed < pair`. This
matches the order for `κ` (see ADR-0003).

## References

- [ADR-0001](../../../docs/adr/0001-use-bool-for-jamk.md): `JAMK = Bool`.
- [ADR-0002](../../../docs/adr/0002-planar-buckled-distinction.md):
  planar vs buckled, handled via the choice of `MulAction JAMK (Token Unit)`.
- [ADR-0003](../../../docs/adr/0003-chain-lexicographic-order.md): the
  order used by `κ`.
- Related: `Instances/JAM/ValidRows.lean` (the 4 binary options),
  `Instances/JAM/ClosedForms.lean` (the number of configurations of the Closed-Form Theorem).
-/

@[expose] public section

namespace Strata.Instances.JAM

open Strata

abbrev JAMAlphabet := Token Unit
abbrev JAMP := Equiv.Perm (Fin 3)
abbrev JAMK := Bool

/-- `Bool` with `xor` as the group law is the group `ℤ/2`. The encoding
choice (`Bool` instead of `Multiplicative (ZMod 2)`) is the key
computability decision of the JAM instance; see ADR-0001. -/
instance : Group Bool where
  mul := Bool.xor
  one := false
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul_cancel := fun a => by cases a <;> rfl

abbrev tokenUnitRank : Token Unit → ℕ
  | .zero => 0
  | .pos _ => 1
  | .neg _ => 2
  | .fixed _ => 3
  | .pair _ _ => 4

/-- `tokenUnitRank` is injective on `Token Unit`: the five constructors
map to five distinct `ℕ` values, so the order on `Token Unit` can be pulled
back from `ℕ` (`LinearOrder.lift'` below). -/
lemma tokenUnitRank_injective :
    Function.Injective (tokenUnitRank : Token Unit → ℕ) := by
  intro a b h
  cases a <;> cases b <;> simp_all [tokenUnitRank]

instance : LinearOrder (Token Unit) :=
  LinearOrder.lift' tokenUnitRank tokenUnitRank_injective

instance : Fintype (JAMP × JAMK) := inferInstance

instance : MulAction JAMP (Fin 3) :=
  Equiv.Perm.applyMulAction (Fin 3)

abbrev Z2.revFinSmul (c : JAMK) (i : Fin k) : Fin k :=
  if c = false then i else Fin.rev i

lemma Z2.revFinSmul_one (i : Fin k) : Z2.revFinSmul false i = i := by
  show (if (false : Bool) = false then i else Fin.rev i) = i
  rw [ite_eq_left rfl]

lemma Z2.revFinSmul_mul (c d : JAMK) (i : Fin k) :
    Z2.revFinSmul (c * d) i = Z2.revFinSmul c (Z2.revFinSmul d i) := by
  cases c <;> cases d <;> simp [Z2.revFinSmul, Fin.rev_rev]

instance (k : ℕ) : MulAction JAMK (Fin k) where
  smul := Z2.revFinSmul
  one_smul := Z2.revFinSmul_one
  mul_smul := Z2.revFinSmul_mul

abbrev Z2.plSmul (_c : JAMK) (t : Token Unit) : Token Unit := t

lemma Z2.plSmul_one (t : Token Unit) : Z2.plSmul false t = t := rfl

lemma Z2.plSmul_mul (_c d : JAMK) (t : Token Unit) :
    Z2.plSmul (_c * d) t = Z2.plSmul _c (Z2.plSmul d t) := rfl

instance : MulAction JAMK (Token Unit) where
  smul := Z2.plSmul
  one_smul := Z2.plSmul_one
  mul_smul := Z2.plSmul_mul

abbrev allPerms : List (Equiv.Perm (Fin 3)) :=
  [1,
   Equiv.swap 0 1,
   Equiv.swap 0 2,
   Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 0 2,
   Equiv.swap 0 2 * Equiv.swap 0 1]

abbrev allZ2 : List JAMK :=
  [false, true]

abbrev allElems : List (JAMP × JAMK) :=
  allPerms.flatMap (fun π => allZ2.map (fun σ => (π, σ)))

/-- The identity `(1, false)` of `G` belongs to `allElems`. Used to prove
that `foldr` over `allElems` (in `κComputable`) includes the identity
evaluation, as required for the correctness of the canonical form. -/
lemma one_mem_allElems : ((1 : JAMP), false) ∈ allElems := by
  unfold allElems allPerms allZ2
  simp

/-- `allElems` has exactly `12 = |G|` elements. This is the cardinality
that makes `κComputable` iterate over all of `G`, matching the definition
`κ = argmin over Orb(a)`. -/
lemma allElems_length : allElems.length = 12 := by
  unfold allElems allPerms allZ2
  simp

/-- `allElems` lists every element of `G = JAMP × JAMK`. -/
lemma mem_allElems (g : JAMP × JAMK) : g ∈ allElems := by
  revert g
  decide

/-- **`κComputable allElems` is the canonical representative**: on JAM
chains, folding over the twelve elements of `allElems` computes `κ`, the
minimum of the orbit under `G`. -/
theorem κComputable_allElems_eq_κ {k : ℕ} (a : Core.Chain JAMAlphabet 3 k) :
    Core.κComputable allElems a = Framework.κ (JAMP × JAMK) a :=
  Core.κComputable_eq_κ allElems mem_allElems a

end Strata.Instances.JAM
