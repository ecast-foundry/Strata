module

public import ColumnarGSets.Alphabets.Marks
public import ColumnarGSets.Framework.Cycles

/-!
# Marks of subgroups on chains

The marks of a subgroup `H ≤ G` on the valid chains (the input of Lemma 4.5)
reduce to marks on single rows in the two situations that occur when the
layer group acts by "keep" or "reverse":

- **(A)** if no element of `H` moves the layers, a chain is fixed by `H` iff
  each of its rows is: `mark H X_k = (mark H R)^k`;
- **(B)** if some `h₀ ∈ H` reverses the layers and every element of `H`
  either keeps or reverses them, then for an even number of layers
  `mark H X_k = (mark H₁ R)^(k/2)`, where `H₁ = H ∩ ker` is the part of `H`
  that keeps the layers: the layers pair up as `{i, rev i}`, the row in
  layer `i` is any row fixed by `H₁`, and the row in layer `rev i` is its
  image by `h₀`.

(B) is proved through `card_semiconj_rev`: the fixed chains are the maps
from the layers to the `H₁`-fixed rows intertwining the reversal with
`h₀ • ·`.

## Main definitions

- `layerKer k`: the elements of `G` acting trivially on `k` layers.
- `fixedByEquiv`: chains fixed by `H` ≃ maps `d` from layers to valid rows
  with `d (τ_h i) = h • d i` for all `h ∈ H`.

## Main results

- **`mark_chains_of_trivial`**: case (A).
- **`mark_chains_of_rev`**: case (B).

## References

- Paper §5.2 (`tab:marks-k2`), Prop. 5.10 (`prop:bplbu`), Lemma 4.5.
-/

@[expose] public section

namespace ColumnarGSets.Alphabets

open ColumnarGSets.Framework Function

variable {S : ColumnarSpec} (R : RowSystem S) (k : ℕ) (H : Subgroup (S.P × S.K))

/-- The elements of `G` acting trivially on `k` layers. -/
def layerKer : Subgroup (S.P × S.K) := ((S.layerAct k).comp (MonoidHom.snd _ _)).ker

lemma mem_layerKer {g : S.P × S.K} : g ∈ layerKer (S := S) k ↔ S.layerAct k g.2 = 1 :=
  MonoidHom.mem_ker

/-- The chains fixed by `H` are the maps from the layers to the valid rows
with `d (τ_h i) = h • d i` for every `h ∈ H`. -/
def fixedByEquiv :
    {x : R.chains k // ∀ h ∈ H, h • x = x} ≃
      {d : Fin k → R // ∀ h ∈ H, ∀ i, d (S.layerAct k h.2 i) = h • d i} where
  toFun x := ⟨fun i => ⟨x.1.1.row i, x.1.2 i⟩, fun h hh i => by
    have hx : h • x.1.1 = x.1.1 := by
      have := congrArg Subtype.val (x.2 h hh)
      rwa [SubMulAction.val_smul] at this
    apply Subtype.ext
    rw [SubMulAction.val_smul]
    show x.1.1.row ((S.layerAct k h.2) i) = h • x.1.1.row i
    conv_lhs => rw [← hx]
    rw [ColumnarSpec.row_smul]
    exact congrArg (fun i' => h • x.1.1.row i') (Equiv.symm_apply_apply _ i)⟩
  invFun d := ⟨⟨ColumnarSpec.Chain.mk fun i => ((d.1 i : S.Row) : Fin S.r → S.A),
      fun i => (d.1 i).2⟩, fun h hh => by
    apply Subtype.ext
    rw [SubMulAction.val_smul]
    apply ColumnarSpec.Chain.ext
    intro i j
    have e := congrArg Subtype.val (d.2 h hh ((S.layerAct k h.2)⁻¹ i))
    rw [SubMulAction.val_smul, show (S.layerAct k h.2) ((S.layerAct k h.2)⁻¹ i) = i from
      Equiv.apply_symm_apply _ i] at e
    show (h • ((d.1 ((S.layerAct k h.2)⁻¹ i) : S.Row))) j = (d.1 i : S.Row) j
    rw [e]⟩
  left_inv x := Subtype.ext (Subtype.ext (ColumnarSpec.Chain.ext fun _ _ => rfl))
  right_inv d := Subtype.ext (funext fun _ => rfl)

/-- **(A)** If no element of `H` moves the layers, the mark of `H` on the
chains is the `k`-th power of its mark on the rows. -/
theorem mark_chains_of_trivial (hH : ∀ h ∈ H, S.layerAct k h.2 = 1) :
    mark H (R.chains k) = mark H R ^ k := by
  unfold mark
  rw [Nat.card_congr (fixedByEquiv R k H)]
  have : Nat.card {w : R // ∀ h ∈ H, h • w = w} ^ k =
      Nat.card (Fin k → {w : R // ∀ h ∈ H, h • w = w}) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]
  rw [this]
  exact Nat.card_congr
    { toFun := fun d i => ⟨d.1 i, fun h hh => by simpa [hH h hh] using (d.2 h hh i).symm⟩
      invFun := fun e => ⟨fun i => (e i).1, fun h hh i => by simpa [hH h hh] using ((e i).2 h hh).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

section Rev

variable {k H}
variable {h₀ : S.P × S.K} (h₀H : h₀ ∈ H) (hrev : S.layerAct k h₀.2 = Fin.revPerm)
  (hdich : ∀ h ∈ H, S.layerAct k h.2 = 1 ∨ S.layerAct k h.2 = Fin.revPerm)
include h₀H hrev

/-- The part of `H` that keeps the layers. -/
abbrev keepPart (k : ℕ) (H : Subgroup (S.P × S.K)) : Subgroup (S.P × S.K) := H ⊓ layerKer k

omit h₀H hrev in
lemma revPerm_mul_self : (Fin.revPerm : Equiv.Perm (Fin k)) * Fin.revPerm = 1 := by
  ext i; simp

/-- The rows fixed by the part of `H` that keeps the layers. -/
abbrev KeepFixed : Type _ := {w : R // ∀ h ∈ keepPart k H, h • w = w}

/-- `h₀` maps rows fixed by `H₁` to rows fixed by `H₁` (`H₁` is normal in `H`). -/
lemma smul_mem_keepFixed (w : KeepFixed R (k := k) (H := H)) :
    ∀ h ∈ keepPart k H, h • (h₀ • w.1) = h₀ • w.1 := by
  intro h hh
  have hconj : h₀⁻¹ * h * h₀ ∈ keepPart k H := by
    have h2 : S.layerAct k h.2 = 1 := (mem_layerKer k).1 hh.2
    refine ⟨H.mul_mem (H.mul_mem (H.inv_mem h₀H) hh.1) h₀H, (mem_layerKer k).2 ?_⟩
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, map_mul, map_mul, map_inv, h2, hrev, mul_one,
      inv_mul_cancel]
  have := w.2 _ hconj
  calc h • (h₀ • w.1) = h₀ • ((h₀⁻¹ * h * h₀) • w.1) := by
        rw [mul_smul, mul_smul, smul_inv_smul]
    _ = h₀ • w.1 := by rw [this]

/-- `h₀` acting on the rows fixed by `H₁`. -/
def h₀Map : KeepFixed R (k := k) (H := H) → KeepFixed R (k := k) (H := H) :=
  fun w => ⟨h₀ • w.1, smul_mem_keepFixed R h₀H hrev w⟩

include hdich in
/-- The maps fixed by `H` are the maps into the `H₁`-fixed rows that
intertwine the reversal with `h₀`. -/
def fixedRevEquiv :
    {d : Fin k → R // ∀ h ∈ H, ∀ i, d (S.layerAct k h.2 i) = h • d i} ≃
      {e : Fin k → KeepFixed R (k := k) (H := H) // Semiconj e Fin.revPerm (h₀Map R h₀H hrev)} where
  toFun d := ⟨fun i => ⟨d.1 i, fun h hh => by
      have := d.2 h hh.1 i
      rw [(mem_layerKer k).1 hh.2] at this
      exact this.symm⟩,
    fun i => Subtype.ext (by
      have := d.2 h₀ h₀H i
      rw [hrev] at this
      exact this)⟩
  invFun e := ⟨fun i => (e.1 i).1, fun h hh i => by
    rcases hdich h hh with h1 | hr
    · rw [h1]
      exact ((e.1 i).2 h ⟨hh, (mem_layerKer k).2 h1⟩).symm
    · have hk : h₀⁻¹ * h ∈ keepPart k H := by
        refine ⟨H.mul_mem (H.inv_mem h₀H) hh, (mem_layerKer k).2 ?_⟩
        rw [Prod.snd_mul, Prod.snd_inv, map_mul, map_inv, hrev, hr, inv_mul_cancel]
      have hfix := (e.1 i).2 _ hk
      have hsc := congrArg Subtype.val (e.2 i)
      rw [hr]
      calc ((e.1 (Fin.revPerm i)) : R) = h₀ • (e.1 i).1 := hsc
        _ = h₀ • ((h₀⁻¹ * h) • (e.1 i).1) := by rw [hfix]
        _ = h • (e.1 i).1 := by rw [← mul_smul, mul_inv_cancel_left]⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := Subtype.ext (funext fun _ => rfl)

include hdich in
/-- **(B)** If `h₀ ∈ H` reverses the layers and every element of `H` keeps
or reverses them, then for an even number of layers the mark of `H` on the
chains is the `(k/2)`-th power of the mark of `H₁ = H ∩ ker` on the rows. -/
theorem mark_chains_of_rev (hk : k % 2 = 0) :
    mark H (R.chains k) = mark (keepPart k H) R ^ (k / 2) := by
  unfold mark
  rw [Nat.card_congr ((fixedByEquiv R k H).trans (fixedRevEquiv R h₀H hrev hdich)),
    card_semiconj_rev, hk, pow_zero, mul_one]
  congr 1
  have hsq : h₀ * h₀ ∈ keepPart k H := by
    refine ⟨H.mul_mem h₀H h₀H, (mem_layerKer k).2 ?_⟩
    rw [Prod.snd_mul, map_mul, hrev, revPerm_mul_self]
  refine Nat.card_congr ((Equiv.subtypeUnivEquiv fun y => ?_))
  apply Subtype.ext
  apply Subtype.ext
  show h₀ • h₀ • y.1.1 = y.1.1
  have := y.2 _ hsq
  rw [← mul_smul]
  exact congrArg Subtype.val this

end Rev

end ColumnarGSets.Alphabets
