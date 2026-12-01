module

public import ColumnarGSets.Alphabets.Marks
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Orbit types: marks decompose over orbits

A finite `G`-set is a disjoint union of orbits, and marks add up over them:

  `β_X(K) = Σ_{orbits O} β_O(K)`.

The mark of `K` on an orbit depends only on the conjugacy class of the
stabilizers of its points (the *orbit type*): two orbits whose stabilizers
are conjugate are isomorphic `G`-sets. Grouping orbits by type gives the
Burnside-ring identity

  `β_X(Uⱼ) = Σᵢ aᵢ(X) · M(G/Uᵢ, Uⱼ)`,

where `aᵢ(X)` is the number of orbits of type `Uᵢ` and `M` is the table of
marks: the input of the USCI-CF monomial (paper `rem:usci-cf`,
`rem:orbit-polynomial`).

## Main results

- `mark_eq_sum_orbits`: `β_X(K) = Σ_O β_{O}(K)`.
- `orbitSub_smul`: the orbit of `g • x` is the orbit of `x`.
- `mark_orbitSub_of_stabilizer_eq`: orbits of points with equal stabilizers
  (in possibly different `G`-sets) have equal marks.

## References

- Paper §5.1–5.2, `rem:usci-cf`, `rem:orbit-polynomial`.
-/

@[expose] public section

namespace ColumnarGSets.Alphabets

open MulAction

variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y]

/-- The orbit of `g • x` is the orbit of `x`. -/
lemma orbitSub_smul (g : G) (x : X) : orbitSub (G := G) (g • x) = orbitSub x :=
  SetLike.ext fun z => by
    show z ∈ orbit G (g • x) ↔ z ∈ orbit G x
    rw [orbit_smul]

/-- **Marks add up over orbits**: `β_X(K) = Σ_O β_O(K)`. -/
theorem mark_eq_sum_orbits [Finite X] (K : Subgroup G) :
    letI := Fintype.ofFinite (Quotient (orbitRel G X))
    mark K X = ∑ O : Quotient (orbitRel G X), mark K (orbitSub (G := G) O.out) := by
  classical
  let _ := Fintype.ofFinite (Quotient (orbitRel G X))
  unfold mark
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv
    (fun x : {x : X // ∀ h ∈ K, h • x = x} => (Quotient.mk _ x.1 : Quotient (orbitRel G X)))),
    Nat.card_sigma]
  refine Finset.sum_congr rfl fun O _ => Nat.card_congr ?_
  have hmem : ∀ x : X, (Quotient.mk _ x : Quotient (orbitRel G X)) = O ↔ x ∈ orbit G O.out := by
    intro x
    conv_lhs => rw [← Quotient.out_eq O]
    rw [Quotient.eq, orbitRel_apply]
  exact
    { toFun := fun x => ⟨⟨x.1.1, (hmem _).1 x.2⟩, fun h hh => Subtype.ext (x.1.2 h hh)⟩
      invFun := fun y => ⟨⟨y.1.1, fun h hh => congrArg Subtype.val (y.2 h hh)⟩, (hmem _).2 y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Orbits of points with equal stabilizers have equal marks**, even in
different `G`-sets. -/
lemma mark_orbitSub_of_stabilizer_eq {x : X} {y : Y} (h : stabilizer G x = stabilizer G y)
    (K : Subgroup G) : mark K (orbitSub (G := G) x) = mark K (orbitSub (G := G) y) :=
  mark_eq_of_equiv (orbitEquiv_equivariant h) K

end ColumnarGSets.Alphabets
