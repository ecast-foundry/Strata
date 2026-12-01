module

public import ColumnarGSets.Alphabets.Equivalence
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Lattice

/-!
# Marks determine a finite `G`-set (paper Lemma 4.5)

For a finite group `G`, the **mark** of a subgroup `H` on a `G`-set `X` is
the number of points of `X` fixed by every element of `H`. The paper's
Lemma 4.5 (`lem:marks-class`):

> two finite `G`-sets are isomorphic iff they have the same marks for every
> subgroup `H`.

This is the general tool to decide whether two encodings of a material
(two alphabets, two row systems) describe the same `G`-set (Theorem D).

## Proof

By induction on `|X|`, peeling one orbit at a time:

1. take `x ∈ X` whose stabilizer `H` has maximal order;
2. `|Y^H| = |X^H| ≥ 1`, so some `y ∈ Y` has `H ≤ Stab(y)`; if the
   inclusion were strict, the marks of `Stab(y)` would give a point of `X`
   with a larger stabilizer than `H`; so `Stab(y) = H`;
3. equal stabilizers make the orbits `G·x` and `G·y` isomorphic, by
   `g·x ↦ g·y`;
4. marks are additive over a decomposition into invariant pieces, so the
   complements of the two orbits have equal marks, and induction applies;
5. the two isomorphisms glue to `X ≃ Y`.

## Main definitions

- `mark H X`: the number of points of `X` fixed by `H`.
- `orbitSub x`, `complSub p`: an orbit and the complement of an invariant
  subset, as `SubMulAction`s.

## Main results

- `mark_eq_of_equiv`: isomorphic `G`-sets have equal marks.
- `mark_add_compl`: marks are additive over `p` and its complement.
- `orbitEquiv`: points with equal stabilizers have isomorphic orbits.
- `glue`: isomorphisms on `p` and on its complement give one on the whole.
- **`exists_equiv_of_marks`** and **`exists_equiv_iff_marks`**: Lemma 4.5.

## References

- Paper §2 `subsec:burnside`, Lemma 4.5 (`lem:marks-class`).
- Local notes `teoria-alfabetos.md` (Theorem D).
-/

@[expose] public section

namespace ColumnarGSets.Alphabets

open MulAction

universe u v

variable {G : Type v} [Group G]

/-! ## Marks -/

/-- The **mark** of a subgroup `H` on a `G`-set `X`: its number of fixed
points. -/
noncomputable def mark (H : Subgroup G) (X : Type*) [MulAction G X] : ℕ :=
  Nat.card {x : X // ∀ h ∈ H, h • x = x}

variable {X Y : Type*} [MulAction G X] [MulAction G Y]

/-- Isomorphic `G`-sets have equal marks. -/
theorem mark_eq_of_equiv {e : X ≃ Y} (he : IsEquivariant (G := G) e) (H : Subgroup G) :
    mark H X = mark H Y :=
  Nat.card_congr
    { toFun := fun x => ⟨e x.1, fun h hh => by rw [← he, x.2 h hh]⟩
      invFun := fun y => ⟨e.symm y.1, fun h hh => by
        apply e.injective
        rw [he, Equiv.apply_symm_apply, y.2 h hh]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

/-- If some element of `H` has no fixed point, the mark of `H` is `0`. -/
theorem mark_eq_zero_of_mem [Finite X] {H : Subgroup G} {g : G} (hg : g ∈ H)
    (h0 : Nat.card {x : X // g • x = x} = 0) : mark H X = 0 := by
  have : Nat.card {x : X // ∀ h ∈ H, h • x = x} ≤ Nat.card {x : X // g • x = x} :=
    Nat.card_le_card_of_injective (fun x => ⟨x.1, x.2 g hg⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun y : {x : X // g • x = x} => y.1) h))
  unfold mark
  omega

/-- The mark of the trivial subgroup (or of any subgroup all of whose
elements are `1`) is the number of points. -/
theorem mark_of_forall_eq_one {H : Subgroup G} (hH : ∀ h ∈ H, h = 1) :
    mark H X = Nat.card X :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun x h hh => by rw [hH h hh, one_smul])

/-! ## Invariant pieces: an orbit and a complement -/

/-- The orbit of `x`, as an invariant subset. -/
def orbitSub (x : X) : SubMulAction G X where
  carrier := orbit G x
  smul_mem' g z hz := by
    obtain ⟨a, rfl⟩ := hz
    exact ⟨g * a, mul_smul g a x⟩

lemma mem_orbitSub {x z : X} : z ∈ orbitSub (G := G) x ↔ ∃ a : G, a • x = z := Iff.rfl

/-- The complement of an invariant subset is invariant. -/
def complSub (p : SubMulAction G X) : SubMulAction G X where
  carrier := (p : Set X)ᶜ
  smul_mem' g z hz h := hz (by simpa using p.smul_mem g⁻¹ h)

lemma mem_complSub {p : SubMulAction G X} {z : X} : z ∈ complSub p ↔ z ∉ p := Iff.rfl

/-- **Marks are additive** over an invariant subset and its complement. -/
theorem mark_add_compl [Finite X] (p : SubMulAction G X) (H : Subgroup G) :
    mark H X = mark H p + mark H (complSub p) := by
  classical
  unfold mark
  rw [← Nat.card_sum]
  refine Nat.card_congr ((Equiv.sumCompl (fun x : {x : X // ∀ h ∈ H, h • x = x} => x.1 ∈ p)).symm.trans
    (Equiv.sumCongr ?_ ?_))
  · exact
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, fun h hh => Subtype.ext (x.1.2 h hh)⟩
        invFun := fun x => ⟨⟨x.1.1, fun h hh => congrArg Subtype.val (x.2 h hh)⟩, x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · exact
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, fun h hh => Subtype.ext (x.1.2 h hh)⟩
        invFun := fun x => ⟨⟨x.1.1, fun h hh => congrArg Subtype.val (x.2 h hh)⟩, x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-! ## Orbits with equal stabilizers are isomorphic -/

section OrbitMap

variable {x : X} {y : Y}

/-- The map `g • x ↦ g • y` on the orbit of `x`. -/
noncomputable def orbitMap (x : X) (y : Y) (z : orbitSub (G := G) x) : orbitSub (G := G) y :=
  ⟨(Classical.choose z.2) • y, ⟨_, rfl⟩⟩

lemma orbitMap_spec (hxy : stabilizer G x ≤ stabilizer G y) (z : orbitSub (G := G) x)
    {a : G} (ha : a • x = z.1) : (orbitMap x y z).1 = a • y := by
  have hc : Classical.choose z.2 • x = z.1 := Classical.choose_spec z.2
  have hst : a⁻¹ * Classical.choose z.2 ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, hc, ← ha, inv_smul_smul]
  have := mem_stabilizer_iff.1 (hxy hst)
  show Classical.choose z.2 • y = a • y
  rw [mul_smul] at this
  calc Classical.choose z.2 • y = a • (a⁻¹ • Classical.choose z.2 • y) := by
        rw [smul_inv_smul]
    _ = a • y := by rw [this]

lemma orbitMap_equivariant (hxy : stabilizer G x ≤ stabilizer G y) :
    ∀ (g : G) (z : orbitSub (G := G) x), orbitMap x y (g • z) = g • orbitMap x y z := by
  intro g z
  apply Subtype.ext
  rw [SubMulAction.val_smul, orbitMap_spec hxy z (Classical.choose_spec z.2), ← mul_smul]
  apply orbitMap_spec hxy
  rw [mul_smul, SubMulAction.val_smul]
  exact congrArg (g • ·) (Classical.choose_spec z.2)

/-- **Points with equal stabilizers have isomorphic orbits.** -/
noncomputable def orbitEquiv (hxy : stabilizer G x = stabilizer G y) :
    orbitSub (G := G) x ≃ orbitSub (G := G) y where
  toFun := orbitMap x y
  invFun := orbitMap y x
  left_inv z := Subtype.ext (by
    rw [orbitMap_spec hxy.ge _ (orbitMap_spec hxy.le z (Classical.choose_spec z.2)).symm]
    exact Classical.choose_spec z.2)
  right_inv z := Subtype.ext (by
    rw [orbitMap_spec hxy.le _ (orbitMap_spec hxy.ge z (Classical.choose_spec z.2)).symm]
    exact Classical.choose_spec z.2)

lemma orbitEquiv_equivariant (hxy : stabilizer G x = stabilizer G y) :
    IsEquivariant (G := G) (orbitEquiv hxy) :=
  orbitMap_equivariant hxy.le

end OrbitMap

/-! ## Gluing -/

/-- Isomorphisms on an invariant subset and on its complement glue to an
isomorphism of the whole `G`-sets. -/
theorem glue (p : SubMulAction G X) (q : SubMulAction G Y)
    {e₁ : p ≃ q} (he₁ : IsEquivariant (G := G) e₁)
    {e₂ : complSub p ≃ complSub q} (he₂ : IsEquivariant (G := G) e₂) :
    ∃ e : X ≃ Y, IsEquivariant (G := G) e := by
  classical
  let e : X ≃ Y := (Equiv.sumCompl (· ∈ p)).symm.trans
    ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ q)))
  have e_pos : ∀ z (hz : z ∈ p), e z = (e₁ ⟨z, hz⟩ : Y) := by
    intro z hz
    change (Equiv.sumCompl (· ∈ q)) ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ p)).symm z)) = _
    rw [Equiv.sumCompl_symm_apply_of_pos hz]
    rfl
  have e_neg : ∀ z (hz : z ∉ p), e z = (e₂ ⟨z, hz⟩ : Y) := by
    intro z hz
    change (Equiv.sumCompl (· ∈ q)) ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ p)).symm z)) = _
    rw [Equiv.sumCompl_symm_apply_of_neg hz]
    rfl
  refine ⟨e, fun g z => ?_⟩
  by_cases hz : z ∈ p
  · rw [e_pos _ (p.smul_mem g hz), e_pos _ hz]
    exact congrArg Subtype.val (he₁ g ⟨z, hz⟩)
  · have hgz : g • z ∉ p := fun h => hz (by simpa using p.smul_mem g⁻¹ h)
    rw [e_neg _ hgz, e_neg _ hz]
    exact congrArg Subtype.val (he₂ g ⟨z, hz⟩)

/-! ## Lemma 4.5 -/

/-- **Lemma 4.5 (marks determine the `G`-set)**: finite `G`-sets with the
same marks for every subgroup are isomorphic. -/
theorem exists_equiv_of_marks [Finite G] :
    ∀ (n : ℕ) (X Y : Type u) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y],
      Nat.card X = n → (∀ H : Subgroup G, mark H X = mark H Y) →
        ∃ e : X ≃ Y, IsEquivariant (G := G) e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y _ _ _ _ hn hmarks
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · -- empty: the mark of the trivial subgroup is the cardinality
    have hcard : Nat.card X = Nat.card Y := by
      have h := hmarks ⊥
      unfold mark at h
      rwa [Nat.card_congr (Equiv.subtypeUnivEquiv fun x (h : G) hh => by
          rw [Subgroup.mem_bot.1 hh, one_smul]),
        Nat.card_congr (Equiv.subtypeUnivEquiv fun x (h : G) hh => by
          rw [Subgroup.mem_bot.1 hh, one_smul])] at h
    have hY : IsEmpty Y := by
      have h0 : Nat.card Y = 0 := by rw [← hcard]; exact Nat.card_of_isEmpty
      exact (Nat.card_eq_zero.1 h0).resolve_right (not_infinite_iff_finite.2 ‹_›)
    exact ⟨Equiv.equivOfIsEmpty X Y, fun _ x => isEmptyElim x⟩
  · -- a point with a stabilizer of maximal order
    obtain ⟨x, hx⟩ := Finite.exists_max (fun x : X => Nat.card (stabilizer G x))
    set H := stabilizer G x
    -- a point of `Y` fixed by `H`
    have hpos : 0 < mark H Y := by
      rw [← hmarks H]
      exact Nat.card_pos_iff.2 ⟨⟨⟨x, fun h hh => hh⟩⟩, inferInstance⟩
    obtain ⟨⟨y, hy⟩⟩ := (Nat.card_pos_iff.1 hpos).1
    have hHK : H ≤ stabilizer G y := fun h hh => hy h hh
    -- its stabilizer is exactly `H`
    have hstab : H = stabilizer G y := by
      apply Subgroup.eq_of_le_of_card_ge hHK
      have hposK : 0 < mark (stabilizer G y) X := by
        rw [hmarks]
        exact Nat.card_pos_iff.2 ⟨⟨⟨y, fun h hh => hh⟩⟩, inferInstance⟩
      obtain ⟨⟨x', hx'⟩⟩ := (Nat.card_pos_iff.1 hposK).1
      exact (Subgroup.card_le_of_le (fun h hh => hx' h hh)).trans (hx x')
    -- isomorphic orbits; recurse on the complements
    let e₁ := orbitEquiv (G := G) (x := x) (y := y) hstab
    have he₁ := orbitEquiv_equivariant (G := G) (x := x) (y := y) hstab
    have hlt : Nat.card (complSub (orbitSub (G := G) x)) < n := by
      rw [← hn]
      have := Fintype.ofFinite X
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := x) (fun h => h ⟨1, one_smul G x⟩)
    have hmarks' : ∀ K : Subgroup G,
        mark K (complSub (orbitSub (G := G) x)) = mark K (complSub (orbitSub (G := G) y)) := by
      intro K
      have h1 := mark_add_compl (orbitSub (G := G) x) K
      have h2 := mark_add_compl (orbitSub (G := G) y) K
      have h3 := mark_eq_of_equiv he₁ K
      have h4 := hmarks K
      omega
    obtain ⟨e₂, he₂⟩ := ih _ hlt _ _ rfl hmarks'
    exact glue _ _ he₁ he₂

/-- **Lemma 4.5**, both directions: finite `G`-sets are isomorphic iff they
have the same marks. -/
theorem exists_equiv_iff_marks [Finite G] (X Y : Type u) [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] :
    (∃ e : X ≃ Y, IsEquivariant (G := G) e) ↔ ∀ H : Subgroup G, mark H X = mark H Y :=
  ⟨fun ⟨_, he⟩ H => mark_eq_of_equiv he H,
   fun h => exists_equiv_of_marks _ X Y rfl h⟩

/-! ## Composing isomorphisms -/

lemma isEquivariant_trans {Z : Type*} [MulAction G Z] {e : X ≃ Y} {f : Y ≃ Z}
    (he : IsEquivariant (G := G) e) (hf : IsEquivariant (G := G) f) :
    IsEquivariant (G := G) (e.trans f) := fun g x => by
  rw [Equiv.trans_apply, Equiv.trans_apply, he g x, hf g (e x)]

lemma isEquivariant_symm {e : X ≃ Y} (he : IsEquivariant (G := G) e) :
    IsEquivariant (G := G) e.symm := fun g y => by
  apply e.injective
  rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]

/-! ## Conjugation and representatives -/

/-- **Marks are invariant under conjugation**: `β_X(g H g⁻¹) = β_X(H)`. -/
theorem mark_map_conj (H : Subgroup G) (g : G) :
    mark (H.map (MulAut.conj g).toMonoidHom) X = mark H X :=
  Nat.card_congr
    { toFun := fun x => ⟨g⁻¹ • x.1, fun h hh => by
        have := x.2 (g * h * g⁻¹) ⟨h, hh, rfl⟩
        rw [mul_smul, mul_smul] at this
        calc h • g⁻¹ • x.1 = g⁻¹ • (g • h • g⁻¹ • x.1) := (inv_smul_smul g _).symm
          _ = g⁻¹ • x.1 := by rw [this]⟩
      invFun := fun x => ⟨g • x.1, fun h hh => by
        obtain ⟨h', hh', rfl⟩ := hh
        show (g * h' * g⁻¹) • g • x.1 = g • x.1
        rw [mul_smul, mul_smul, inv_smul_smul, x.2 h' hh']⟩
      left_inv := fun x => Subtype.ext (smul_inv_smul g x.1)
      right_inv := fun x => Subtype.ext (inv_smul_smul g x.1) }

/-- **Lemma 4.5 with representatives**: if every subgroup is conjugate to one
of the `U i`, it suffices to compare the marks of the `U i`. -/
theorem exists_equiv_of_marks_reps [Finite G] {ι : Type*} (U : ι → Subgroup G)
    (hU : ∀ H : Subgroup G, ∃ i g, H = (U i).map (MulAut.conj g).toMonoidHom)
    (X Y : Type u) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]
    (h : ∀ i, mark (U i) X = mark (U i) Y) : ∃ e : X ≃ Y, IsEquivariant (G := G) e :=
  exists_equiv_of_marks _ X Y rfl fun H => by
    obtain ⟨i, g, rfl⟩ := hU H
    rw [mark_map_conj, mark_map_conj, h i]

end ColumnarGSets.Alphabets
