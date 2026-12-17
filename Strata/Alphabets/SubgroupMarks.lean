module

public import Strata.Alphabets.Marks
public import Strata.Framework.Cycles
public import Strata.Framework.FixedPoints

/-!
# Marks of subgroups on chains

The marks of a subgroup `H ≤ G` on the valid chains (the input of the Marks Lemma)
reduce to marks on single rows in the two situations that occur when the
layer group acts by "keep" or "reverse":

- **(A)** if no element of `H` moves the layers, a chain is fixed by `H` iff
  each of its rows is: `mark H X_k = (mark H R)^n`;
- **(B)** if some `h₀ ∈ H` reverses the layers and every element of `H`
  either keeps or reverses them, then for an even number of layers
  `mark H X_k = (mark H₁ R)^(n/2)`, where `H₁ = H ∩ ker` is the part of `H`
  that keeps the layers: the layers pair up as `{i, rev i}`, the row in
  layer `i` is any row fixed by `H₁`, and the row in layer `rev i` is its
  image by `h₀`.

(B) is proved through `card_semiconj_rev`: the fixed chains are the maps
from the layers to the `H₁`-fixed rows intertwining the reversal with
`h₀ • ·`.

## Main definitions

- `layerKer n`: the elements of `G` acting trivially on `n` layers.
- `fixedByEquiv`: chains fixed by `H` ≃ maps `d` from layers to valid rows
  with `d (τ_h i) = h • d i` for all `h ∈ H`.

## Main results

- **`mark_chains_of_trivial`**: case (A).
- **`mark_chains_of_rev_all`**: case (B), any number of layers;
  `mark_chains_of_rev`: its even case.
- **`mark_chains_eq_chainMarkOf`**: both cases at once, for any spec whose
  layer group reverses the stack (`v ↦ Fin.revPerm`, as in JAM and in every
  flip spec): the mark of any subgroup `H` (given by the finite set `U` of
  its elements) on the `n`-layer chains, for every `n`, from the row triple
  `rowTripleOf R U = (H keeps the layers?, β_R(H), β_R(H ∩ G⁺))`.

## References

-/

@[expose] public section

namespace Strata.Alphabets

open Strata.Framework Function

variable {S : ColumnarSpec} (R : RowSystem S) (n : ℕ) (H : Subgroup S.G)

/-- The elements of `G` acting trivially on `n` layers. -/
def layerKer : Subgroup S.G := (S.layerAct n).ker

lemma mem_layerKer {g : S.G} : g ∈ layerKer (S := S) n ↔ S.layerAct n g = 1 :=
  MonoidHom.mem_ker

/-- The chains fixed by `H` are the maps from the layers to the valid rows
with `d (τ_h i) = h • d i` for every `h ∈ H`. -/
def fixedByEquiv :
    {x : R.chains n // ∀ h ∈ H, h • x = x} ≃
      {d : Fin n → R // ∀ h ∈ H, ∀ i, d (S.layerAct n h i) = h • d i} where
  toFun x := ⟨fun i => ⟨x.1.1.row i, x.1.2 i⟩, fun h hh i => by
    have hx : h • x.1.1 = x.1.1 := by
      have := congrArg Subtype.val (x.2 h hh)
      rwa [SubMulAction.val_smul] at this
    apply Subtype.ext
    rw [SubMulAction.val_smul]
    show x.1.1.row ((S.layerAct n h) i) = h • x.1.1.row i
    conv_lhs => rw [← hx]
    rw [ColumnarSpec.row_smul]
    exact congrArg (fun i' => h • x.1.1.row i') (Equiv.symm_apply_apply _ i)⟩
  invFun d := ⟨⟨ColumnarSpec.Chain.mk fun i => ((d.1 i : S.Row) : Fin S.r → S.A),
      fun i => (d.1 i).2⟩, fun h hh => by
    apply Subtype.ext
    rw [SubMulAction.val_smul]
    apply ColumnarSpec.Chain.ext
    intro i j
    have e := congrArg Subtype.val (d.2 h hh ((S.layerAct n h)⁻¹ i))
    rw [SubMulAction.val_smul, show (S.layerAct n h) ((S.layerAct n h)⁻¹ i) = i from
      Equiv.apply_symm_apply _ i] at e
    show (h • ((d.1 ((S.layerAct n h)⁻¹ i) : S.Row))) j = (d.1 i : S.Row) j
    rw [e]⟩
  left_inv x := Subtype.ext (Subtype.ext (ColumnarSpec.Chain.ext fun _ _ => rfl))
  right_inv d := Subtype.ext (funext fun _ => rfl)

/-- **(A)** If no element of `H` moves the layers, the mark of `H` on the
chains is the `n`-th power of its mark on the rows. -/
theorem mark_chains_of_trivial (hH : ∀ h ∈ H, S.layerAct n h = 1) :
    mark H (R.chains n) = mark H R ^ n := by
  unfold mark
  rw [Nat.card_congr (fixedByEquiv R n H)]
  have : Nat.card {w : R // ∀ h ∈ H, h • w = w} ^ n =
      Nat.card (Fin n → {w : R // ∀ h ∈ H, h • w = w}) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
  rw [this]
  exact Nat.card_congr
    { toFun := fun d i => ⟨d.1 i, fun h hh => by simpa [hH h hh] using (d.2 h hh i).symm⟩
      invFun := fun e => ⟨fun i => (e i).1, fun h hh i => by simpa [hH h hh] using ((e i).2 h hh).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

section Rev

variable {n H}
variable {h₀ : S.G} (h₀H : h₀ ∈ H) (hrev : S.layerAct n h₀ = Fin.revPerm)
  (hdich : ∀ h ∈ H, S.layerAct n h = 1 ∨ S.layerAct n h = Fin.revPerm)
include h₀H hrev

/-- The part of `H` that keeps the layers. -/
abbrev keepPart (n : ℕ) (H : Subgroup (S.G)) : Subgroup (S.G) := H ⊓ layerKer n

omit h₀H hrev in
lemma revPerm_mul_self : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
  ext i; simp

/-- The rows fixed by the part of `H` that keeps the layers. -/
abbrev KeepFixed : Type _ := {w : R // ∀ h ∈ keepPart n H, h • w = w}

/-- `h₀` maps rows fixed by `H₁` to rows fixed by `H₁` (`H₁` is normal in `H`). -/
lemma smul_mem_keepFixed (w : KeepFixed R (n := n) (H := H)) :
    ∀ h ∈ keepPart n H, h • (h₀ • w.1) = h₀ • w.1 := by
  intro h hh
  have hconj : h₀⁻¹ * h * h₀ ∈ keepPart n H := by
    have h2 : S.layerAct n h = 1 := (mem_layerKer n).1 hh.2
    refine ⟨H.mul_mem (H.mul_mem (H.inv_mem h₀H) hh.1) h₀H, (mem_layerKer n).2 ?_⟩
    rw [map_mul, map_mul, map_inv, h2, hrev, mul_one,
      inv_mul_cancel]
  have := w.2 _ hconj
  calc h • (h₀ • w.1) = h₀ • ((h₀⁻¹ * h * h₀) • w.1) := by
        rw [mul_smul, mul_smul, smul_inv_smul]
    _ = h₀ • w.1 := by rw [this]

/-- `h₀` acting on the rows fixed by `H₁`. -/
def h₀Map : KeepFixed R (n := n) (H := H) → KeepFixed R (n := n) (H := H) :=
  fun w => ⟨h₀ • w.1, smul_mem_keepFixed R h₀H hrev w⟩

include hdich in
/-- The maps fixed by `H` are the maps into the `H₁`-fixed rows that
intertwine the reversal with `h₀`. -/
def fixedRevEquiv :
    {d : Fin n → R // ∀ h ∈ H, ∀ i, d (S.layerAct n h i) = h • d i} ≃
      {e : Fin n → KeepFixed R (n := n) (H := H) // Semiconj e Fin.revPerm (h₀Map R h₀H hrev)} where
  toFun d := ⟨fun i => ⟨d.1 i, fun h hh => by
      have := d.2 h hh.1 i
      rw [(mem_layerKer n).1 hh.2] at this
      exact this.symm⟩,
    fun i => Subtype.ext (by
      have := d.2 h₀ h₀H i
      rw [hrev] at this
      exact this)⟩
  invFun e := ⟨fun i => (e.1 i).1, fun h hh i => by
    rcases hdich h hh with h1 | hr
    · rw [h1]
      exact ((e.1 i).2 h ⟨hh, (mem_layerKer n).2 h1⟩).symm
    · have hk : h₀⁻¹ * h ∈ keepPart n H := by
        refine ⟨H.mul_mem (H.inv_mem h₀H) hh, (mem_layerKer n).2 ?_⟩
        rw [map_mul, map_inv, hrev, hr, inv_mul_cancel]
      have hfix := (e.1 i).2 _ hk
      have hsc := congrArg Subtype.val (e.2 i)
      rw [hr]
      calc ((e.1 (Fin.revPerm i)) : R) = h₀ • (e.1 i).1 := hsc
        _ = h₀ • ((h₀⁻¹ * h) • (e.1 i).1) := by rw [hfix]
        _ = h • (e.1 i).1 := by rw [← mul_smul, mul_inv_cancel_left]⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := Subtype.ext (funext fun _ => rfl)

include hdich in
/-- The rows fixed by `H₁` that are also fixed by `h₀` are the rows fixed
by all of `H`. -/
def keepFixedEquiv :
    {y : KeepFixed R (n := n) (H := H) // h₀Map R h₀H hrev y = y} ≃
      {w : R // ∀ h ∈ H, h • w = w} where
  toFun y := ⟨y.1.1, fun h hh => by
    have hy : h₀ • y.1.1 = y.1.1 := congrArg Subtype.val y.2
    rcases hdich h hh with h1 | hr
    · exact y.1.2 h ⟨hh, (mem_layerKer n).2 h1⟩
    · have hk : h₀⁻¹ * h ∈ keepPart n H := by
        refine ⟨H.mul_mem (H.inv_mem h₀H) hh, (mem_layerKer n).2 ?_⟩
        rw [map_mul, map_inv, hrev, hr, inv_mul_cancel]
      calc h • y.1.1 = h₀ • ((h₀⁻¹ * h) • y.1.1) := by rw [← mul_smul, mul_inv_cancel_left]
        _ = h₀ • y.1.1 := by rw [y.1.2 _ hk]
        _ = y.1.1 := hy⟩
  invFun w := ⟨⟨w.1, fun h hh => w.2 h hh.1⟩, Subtype.ext (w.2 h₀ h₀H)⟩
  left_inv _ := rfl
  right_inv _ := rfl

include hdich in
/-- **(B), any number of layers**: if `h₀ ∈ H` reverses the layers and every
element of `H` keeps or reverses them, the mark of `H` on the chains is
`(mark of H₁ on rows)^(n/2) · (mark of H on rows)^(n%2)`: the layers pair
up, and when `n` is odd the middle layer must be fixed by all of `H`. -/
theorem mark_chains_of_rev_all :
    mark H (R.chains n) = mark (keepPart n H) R ^ (n / 2) * mark H R ^ (n % 2) := by
  unfold mark
  rw [Nat.card_congr ((fixedByEquiv R n H).trans (fixedRevEquiv R h₀H hrev hdich)),
    card_semiconj_rev, Nat.card_congr (keepFixedEquiv R h₀H hrev hdich)]
  congr 2
  have hsq : h₀ * h₀ ∈ keepPart n H := by
    refine ⟨H.mul_mem h₀H h₀H, (mem_layerKer n).2 ?_⟩
    rw [map_mul, hrev, revPerm_mul_self]
  refine Nat.card_congr ((Equiv.subtypeUnivEquiv fun y => ?_))
  apply Subtype.ext
  apply Subtype.ext
  show h₀ • h₀ • y.1.1 = y.1.1
  have := y.2 _ hsq
  rw [← mul_smul]
  exact congrArg Subtype.val this

include hdich in
/-- **(B)** for an even number of layers. -/
theorem mark_chains_of_rev (hk : n % 2 = 0) :
    mark H (R.chains n) = mark (keepPart n H) R ^ (n / 2) := by
  rw [mark_chains_of_rev_all R h₀H hrev hdich, hk, pow_zero, mul_one]

end Rev

/-- With at least two layers, reversing them is not the identity. -/
lemma revPerm_ne_one {n : ℕ} (hn : 2 ≤ n) : (Fin.revPerm : Equiv.Perm (Fin n)) ≠ 1 := by
  intro h
  have := congrArg (fun σ : Equiv.Perm (Fin n) => (σ ⟨0, by omega⟩ : ℕ)) h
  simp [Fin.val_rev] at this
  omega


/-! ## Subgroups given by their elements -/

/-- A subgroup given by the finite set of its elements (closure under the
group operations checked by the caller, e.g. by computation). -/
def finsetSubgroup {G : Type*} [Group G] (U : Finset G) (h1 : (1 : G) ∈ U)
    (hmul : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) (hinv : ∀ a ∈ U, a⁻¹ ∈ U) : Subgroup G where
  carrier := ↑U
  one_mem' := h1
  mul_mem' ha hb := hmul _ ha _ hb
  inv_mem' ha := hinv _ ha

lemma mem_finsetSubgroup {G : Type*} [Group G] {U : Finset G} {h1 hmul hinv} {g : G} :
    g ∈ finsetSubgroup U h1 hmul hinv ↔ g ∈ U := Iff.rfl

/-! ## Marks of any subgroup on chains, from a row triple -/

end Strata.Alphabets

namespace Strata.Alphabets

open Strata.Framework Function

variable {S : ProductSpec}

section Triple

variable [Fintype S.A] [DecidableEq S.A] [DecidableEq S.K] (R : RowSystem S) [DecidablePred (· ∈ R)]

/-- The number of valid rows fixed by every element of `U`. -/
def rowMarkOf (U : Finset (S.P × S.K)) : ℕ :=
  (Finset.univ.filter fun w : S.Row => w ∈ R ∧ ∀ h ∈ U, h • w = w).card

/-- The row data of a subgroup given by its elements `U`: whether it keeps
the layers, its mark on rows, and the mark of its layer-keeping part. -/
def rowTripleOf (U : Finset (S.P × S.K)) : Bool × ℕ × ℕ :=
  (decide (∀ h ∈ U, h.2 = 1), rowMarkOf R U, rowMarkOf R (U.filter (·.2 = 1)))

omit [Fintype S.A] [DecidableEq S.A] [DecidableEq S.K] in
/-- The mark on `n`-layer chains from a row triple: `aⁿ` if the subgroup
keeps the layers, `b^(n/2) · a^(n%2)` otherwise. -/
def chainMarkOf (t : Bool × ℕ × ℕ) (n : ℕ) : ℕ :=
  if t.1 then t.2.1 ^ n else t.2.2 ^ (n / 2) * t.2.1 ^ (n % 2)

omit [DecidableEq S.K] in
lemma mark_eq_rowMarkOf (H : Subgroup (S.P × S.K)) (U : Finset (S.P × S.K))
    (hU : ∀ g, g ∈ H ↔ g ∈ U) : mark H R = rowMarkOf R U := by
  rw [rowMarkOf, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun w => ⟨w.1.1, w.1.2, fun h hh => congrArg Subtype.val (w.2 h ((hU h).2 hh))⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, fun h hh => Subtype.ext (w.2.2 h ((hU h).1 hh))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **The mark of any subgroup on the chains, for every `n`**, from the row
triple of its elements, for a spec whose layer group reverses the stack:
every `t ≠ 1` of `K` acts on the layers by `Fin.revPerm`. -/
theorem mark_chains_eq_chainMarkOf
    (hrev : ∀ (n : ℕ) (t : S.K), t ≠ 1 → S.layerAct n t = Fin.revPerm)
    (H : Subgroup (S.P × S.K)) (U : Finset (S.P × S.K)) (hU : ∀ g, g ∈ H ↔ g ∈ U) (n : ℕ) :
    mark H (R.chains n) = chainMarkOf (rowTripleOf R U) n := by
  have hdich : ∀ h ∈ H, S.layerAct n h.2 = 1 ∨ S.layerAct n h.2 = Fin.revPerm := by
    intro h _
    by_cases h1 : h.2 = 1
    · exact Or.inl (by rw [h1, map_one])
    · exact Or.inr (hrev n h.2 h1)
  by_cases hp : ∀ h ∈ U, h.2 = 1
  · rw [mark_chains_of_trivial R n H
      (fun h hh => by rw [ProductSpec.toSpec_layerAct, hp h ((hU h).1 hh), map_one]),
      mark_eq_rowMarkOf R H U hU]
    unfold chainMarkOf rowTripleOf
    simp [decide_eq_true hp]
  · push Not at hp
    obtain ⟨h₀, h₀U, hv⟩ := hp
    rw [mark_chains_of_rev_all R ((hU h₀).2 h₀U) (hrev n h₀.2 hv) hdich,
      mark_eq_rowMarkOf R H U hU]
    have hd : decide (∀ h ∈ U, h.2 = 1) = false := decide_eq_false fun h => hv (h h₀ h₀U)
    simp only [chainMarkOf, rowTripleOf, hd, Bool.false_eq_true, ite_false]
    congr 1
    rcases lt_or_ge n 2 with hn | hn
    · rw [show n / 2 = 0 by omega, pow_zero, pow_zero]
    · congr 1
      refine mark_eq_rowMarkOf R _ _ fun g => ?_
      rw [Subgroup.mem_inf, mem_layerKer, ProductSpec.toSpec_layerAct, Finset.mem_filter, hU]
      refine and_congr_right fun _ => ⟨fun hk => ?_, fun h1 => by rw [h1, map_one]⟩
      by_contra h1
      exact revPerm_ne_one hn ((hrev n g.2 h1).symm.trans hk)

/-! ### Row systems generated by one row: marks counted on the group -/

section Orbit

variable [DecidableEq S.P] [Fintype S.P] [Fintype S.K]

/-- The mark of a set of elements on one row orbit, counted on the group:
`#{x : (x⁻¹ h x) • b = b for all h ∈ U} / |Stab(b)|` (`rowMarkOf_eq_orbitMark`).
Cheap enough for the kernel: one row and the elements of the group. -/
def orbitMark (b : S.Row) (U : Finset (S.P × S.K)) : ℕ :=
  (Finset.univ.filter fun x : S.P × S.K => ∀ h ∈ U, (x⁻¹ * h * x) • b = b).card /
    (Finset.univ.filter fun x : S.P × S.K => x • b = b).card

/-- **Marks on rows of one orbit**, from the group alone
(`RowSystem.card_fixedSet_orbit_mul`). -/
lemma rowMarkOf_eq_orbitMark (b : S.Row) (hR : ∀ w, w ∈ R ↔ ∃ x : S.P × S.K, x • b = w)
    (U : Finset (S.P × S.K)) : rowMarkOf R U = orbitMark b U := by
  have h := RowSystem.card_fixedSet_orbit_mul R U b hR
  have hpos : 0 < (Finset.univ.filter fun x : S.P × S.K => x • b = b).card :=
    Finset.card_pos.2 ⟨1, by simp⟩
  rw [orbitMark, ← h, Nat.mul_div_cancel _ hpos, rowMarkOf]
  convert rfl

/-- The row triple of a row system generated by one base row, computed on
the group. -/
lemma rowTripleOf_eq_orbit (b : S.Row) (hR : ∀ w, w ∈ R ↔ ∃ x : S.P × S.K, x • b = w)
    (U : Finset (S.P × S.K)) :
    rowTripleOf R U =
      (decide (∀ h ∈ U, h.2 = 1), orbitMark b U, orbitMark b (U.filter (·.2 = 1))) := by
  simp only [rowTripleOf, rowMarkOf_eq_orbitMark R b hR]
  convert rfl

omit [DecidablePred (· ∈ R)] in
/-- The row triple of an option with one base row, from the group alone. -/
lemma rowTripleOf_rowsOf (b : S.Row) [DecidablePred (· ∈ ColumnarSpec.rowsOf b)]
    (U : Finset (S.P × S.K)) :
    rowTripleOf (ColumnarSpec.rowsOf b) U =
      (decide (∀ h ∈ U, h.2 = 1), orbitMark b U, orbitMark b (U.filter (·.2 = 1))) :=
  rowTripleOf_eq_orbit _ b (fun _ => ColumnarSpec.mem_rowsOf) U

end Orbit

end Triple

end Strata.Alphabets

namespace Strata.Alphabets

open Strata.Framework MulAction

variable {S : ColumnarSpec}

/-- A row system generated by one base row is the orbit of that row. -/
def generatedOrbitEquiv (b : S.Row) :
    ColumnarSpec.rowsOf b ≃ orbitSub (G := S.G) b where
  toFun w := ⟨w.1, by
    obtain ⟨b', hb', g, hg⟩ := w.2
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hb'
    exact ⟨g, by rw [← hg, hb']⟩⟩
  invFun w := ⟨w.1, by
    obtain ⟨g, hg⟩ := w.2
    exact ⟨b, by simp, g, hg⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma generatedOrbitEquiv_equivariant (b : S.Row) :
    IsEquivariant (G := S.G) (generatedOrbitEquiv b) := fun _ _ => rfl

/-- **Rows generated by base rows with the same stabilizer give isomorphic
chain sets, for every number of layers.** -/
theorem chainsEquiv_of_stabilizer_eq (b b' : S.Row)
    (h : stabilizer (S.G) b = stabilizer (S.G) b') (n : ℕ) :
    ∃ E : (ColumnarSpec.rowsOf b).chains n ≃ (ColumnarSpec.rowsOf b').chains n,
      IsEquivariant (G := S.G) E :=
  chainsEquiv_of_rowsEquiv
    (isEquivariant_trans (generatedOrbitEquiv_equivariant b)
      (isEquivariant_trans (orbitEquiv_equivariant h)
        (isEquivariant_symm (generatedOrbitEquiv_equivariant b')))) n

end Strata.Alphabets
