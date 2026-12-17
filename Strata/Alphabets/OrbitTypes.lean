module

public import Strata.Framework.OrbitCount
public import Strata.Alphabets.Marks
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
marks: the input of the USCI-CF monomial.

## Main results

- `mark_eq_sum_orbits`: `β_X(K) = Σ_O β_{O}(K)`.
- `orbitSub_smul`: the orbit of `g • x` is the orbit of `x`.
- `mark_orbitSub_of_stabilizer_eq`: orbits of points with equal stabilizers
  (in possibly different `G`-sets) have equal marks.
- **`card_type_comap`**: types when the group acts through a surjective
  homomorphism, as the scaffold of the PbO-type cell does.
- `orbitClass`, `classMult`: the type of an orbit and the number of orbits
  of each type, for any classification of the subgroups by representatives.
- **`marks_system_of_table`**: the Burnside-ring identity
  `β_X(Uⱼ) = Σᵢ aᵢ(X) · M(i, j)`, for any finite group, any representatives
  `Uᵢ` of its subgroup classes and any model orbits realizing the table `M`.

## References

-/

@[expose] public section

namespace Strata.Alphabets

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

/-! ## Orbit types for any classification of the subgroups -/

section Classes

variable {ι : Type*} (U : ι → Subgroup G)
  (hc : ∀ H : Subgroup G, ∃ i g, H = (U i).map (MulAut.conj g).toMonoidHom)
  (X)

/-- The **type** of an orbit: the representative `Uᵢ` to which the stabilizers
of its points are conjugate. -/
noncomputable def orbitClass (O : Quotient (orbitRel G X)) : ι :=
  Classical.choose (hc (stabilizer G O.out))

lemma orbitClass_spec (O : Quotient (orbitRel G X)) :
    ∃ g : G, stabilizer G O.out = (U (orbitClass X U hc O)).map (MulAut.conj g).toMonoidHom :=
  Classical.choose_spec (hc (stabilizer G O.out))

/-- **The multiplicity `aᵢ(X)`**: the number of orbits of type `Uᵢ`. -/
noncomputable def classMult (i : ι) : ℕ :=
  Nat.card {O : Quotient (orbitRel G X) // orbitClass X U hc O = i}

variable {U hc}
variable {Z : Type*} [MulAction G Z] (model : ι → Z) (hstab : ∀ i, stabilizer G (model i) = U i)
  (M : ι → ι → ℕ) (hM : ∀ i j, mark (U j) (orbitSub (G := G) (model i)) = M i j)
include hstab hM

/-- The mark of `Uⱼ` on an orbit depends only on its type. -/
lemma mark_orbit_of_table (O : Quotient (orbitRel G X)) (j : ι) :
    mark (U j) (orbitSub (G := G) O.out) = M (orbitClass X U hc O) j := by
  obtain ⟨g, hg⟩ := orbitClass_spec X U hc O
  have hstab' : stabilizer G (g⁻¹ • O.out) = stabilizer G (model (orbitClass X U hc O)) := by
    have hcomp : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
        MonoidHom.id G := MonoidHom.ext fun h => by simp [mul_assoc]
    rw [stabilizer_smul_eq_stabilizer_map_conj, hg, Subgroup.map_map, hcomp, Subgroup.map_id,
      hstab]
  rw [← orbitSub_smul g⁻¹ O.out, mark_orbitSub_of_stabilizer_eq hstab', hM]

/-- **The Burnside-ring identity**: `β_X(Uⱼ) = Σᵢ aᵢ(X) · M(i, j)`. -/
theorem marks_system_of_table [Fintype ι] [DecidableEq ι] [Finite X] (j : ι) :
    mark (U j) X = ∑ i, classMult X U hc i * M i j := by
  classical
  let _ := Fintype.ofFinite (Quotient (orbitRel G X))
  rw [mark_eq_sum_orbits]
  rw [Finset.sum_congr rfl fun O _ => mark_orbit_of_table (hc := hc) X model hstab M hM O j]
  rw [← Finset.sum_fiberwise Finset.univ (orbitClass X U hc)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun O hO => by rw [(Finset.mem_filter.1 hO).2], Finset.sum_const,
    smul_eq_mul, classMult, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Classes

/-! ## Types along a surjective homomorphism

If `G` acts on `X` as a group `H` acts on `Y`, through a surjective
`π : G →* H`, the orbits of `X` whose stabilizer is conjugate to `π⁻¹(Uᵢ)`
are the orbits of `Y` of type `Uᵢ`. -/

section Transport

variable {H Y : Type*} [Group H] [MulAction H Y]

lemma mem_map_conj_iff {K : Subgroup H} {g k : H} :
    k ∈ K.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * k * g ∈ K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [mul_assoc] using hx
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

variable {ι : Type*} {U : ι → Subgroup H}
  {hc : ∀ K : Subgroup H, ∃ i g, K = (U i).map (MulAut.conj g).toMonoidHom}

/-- The type of an orbit, read off any of its points. -/
lemma orbitClass_mk_eq_iff (hu : ∀ i j g, (U i).map (MulAut.conj g).toMonoidHom = U j → i = j)
    (y : Y) (i : ι) :
    orbitClass Y U hc (Quotient.mk _ y) = i ↔
      ∃ h : H, stabilizer H y = (U i).map (MulAut.conj h).toMonoidHom := by
  obtain ⟨a, ha⟩ := orbitClass_spec Y U hc (Quotient.mk _ y)
  obtain ⟨b, hb⟩ : ∃ b : H, b • y = (Quotient.mk (orbitRel H Y) y).out :=
    mem_orbit_iff.1 (Quotient.mk_out (s := orbitRel H Y) y)
  have hy : ∀ k, k ∈ stabilizer H y ↔
      a⁻¹ * (b * k * b⁻¹) * a ∈ U (orbitClass Y U hc (Quotient.mk _ y)) := fun k => by
    rw [← mem_map_conj_iff, ← ha, ← hb, mem_stabilizer_iff, mem_stabilizer_iff,
      smul_smul, inv_mul_cancel_right, mul_smul, smul_left_cancel_iff]
  constructor
  · rintro rfl
    refine ⟨b⁻¹ * a, Subgroup.ext fun k => ?_⟩
    rw [hy, mem_map_conj_iff]
    simp [mul_assoc]
  · rintro ⟨h, hh⟩
    refine (hu i _ (a⁻¹ * b * h) (Subgroup.ext fun k => ?_)).symm
    have h1 := hy (b⁻¹ * a * k * a⁻¹ * b)
    rw [hh, mem_map_conj_iff] at h1
    rw [mem_map_conj_iff]
    simpa [mul_assoc] using h1

variable {G X : Type*} [Group G] [MulAction G X] (π : G →* H) (hπ : Function.Surjective π)
  (φ : X ≃ Y) (hφ : ∀ (g : G) x, φ (g • x) = π g • φ x)

include hφ in
/-- The stabilizer of `x` is the preimage of the stabilizer of `φ x`. -/
lemma stabilizer_eq_comap (x : X) : stabilizer G x = (stabilizer H (φ x)).comap π := by
  ext g
  rw [Subgroup.mem_comap, mem_stabilizer_iff, mem_stabilizer_iff, ← hφ, φ.injective.eq_iff]

include hπ hφ in
/-- **Orbit types along a surjective homomorphism**: the orbits of `X` with
stabilizer conjugate to `π⁻¹(Uᵢ)` are as many as the orbits of `Y` of type
`Uᵢ`. -/
theorem card_type_comap (hu : ∀ i j g, (U i).map (MulAut.conj g).toMonoidHom = U j → i = j)
    (i : ι) :
    Nat.card {O : Quotient (orbitRel G X) //
        ∃ g : G, stabilizer G O.out = ((U i).comap π).map (MulAut.conj g).toMonoidHom} =
      classMult Y U hc i := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Framework.orbitsEquivOfSurjective π hπ φ hφ) fun O => ?_)
  have hO : Framework.orbitsEquivOfSurjective π hπ φ hφ O = Quotient.mk _ (φ O.out) := by
    conv_lhs => rw [← Quotient.out_eq O]
    rfl
  rw [hO, orbitClass_mk_eq_iff hu, stabilizer_eq_comap π φ hφ]
  have key : ∀ g : G, ((U i).comap π).map (MulAut.conj g).toMonoidHom =
      ((U i).map (MulAut.conj (π g)).toMonoidHom).comap π := fun g => by
    ext k
    rw [mem_map_conj_iff, Subgroup.mem_comap, Subgroup.mem_comap, mem_map_conj_iff]
    simp
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨π g, Subgroup.comap_injective hπ (hg.trans (key g))⟩
  · rintro ⟨h, hh⟩
    obtain ⟨g, rfl⟩ := hπ h
    exact ⟨g, by rw [hh, key]⟩

end Transport

end Strata.Alphabets
