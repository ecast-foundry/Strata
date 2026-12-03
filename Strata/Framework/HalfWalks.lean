module

public import Strata.Framework.Walks
public import Mathlib.Data.Fin.Rev
public import Mathlib.Algebra.Group.End

/-!
# Chained maps that intertwine the reversal: the lower half

A map `d : Fin n → Y` with `d (rev i) = f (d i)` (it intertwines the
reversal of the layers with `f`) is determined by its lower half. When
`d` is also chained for a relation `B` that `f` reverses
(`B x y → B (f y) (f x)`), the lower half is a chained map into the points
fixed by `f ∘ f`, with one condition at the middle:

- `n = 2h` (`revHalfEven`): the last term `y` of the half satisfies
  `B y (f y)` (it lies below its own image);
- `n = 2h + 1` (`revHalfOdd`): the middle term is fixed by `f`.

When `d` intertwines the identity instead, it is a chained map into the
points fixed by `f` (`keepEquiv`).

ADR-0019, phase 1.
-/

@[expose] public section

namespace Strata.Framework

open Function

variable {Y : Type*} (f : Y → Y) (B : Y → Y → Prop)

/-- The points fixed by `f ∘ f`. -/
abbrev Fix2 : Type _ := {y // f (f y) = y}

/-- `B` on the points fixed by `f ∘ f`. -/
abbrev B2 : Fix2 f → Fix2 f → Prop := fun a b => B a.1 b.1

lemma fix2_of_semiconj {n : ℕ} {d : Fin n → Y} (hd : Semiconj d Fin.revPerm f) (i : Fin n) :
    f (f (d i)) = d i := by
  have h1 := hd i
  have h2 := hd (Fin.revPerm i)
  simp only [Fin.revPerm_apply, Fin.rev_rev] at h1 h2
  rw [← h1, ← h2]

variable {f B}

/-- **Keeping the layers**: a chained map that intertwines the identity of
the layers with `f` is a chained map into the points fixed by `f`. -/
def keepEquiv (n : ℕ) :
    {d : Fin n → Y // Semiconj d ⇑(1 : Equiv.Perm (Fin n)) f ∧ Chained B d} ≃
      {e : Fin n → {y // f y = y} // Chained (fun a b => B a.1 b.1) e} where
  toFun d := ⟨fun i => ⟨d.1 i, (d.2.1 i).symm⟩, d.2.2⟩
  invFun e := ⟨fun i => (e.1 i).1, fun i => (e.1 i).2.symm, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The lower half, even length.** -/
def revHalfEven (hB : ∀ x y, B x y → B (f y) (f x)) (h : ℕ) :
    {d : Fin (2 * h) → Y // Semiconj d Fin.revPerm f ∧ Chained B d} ≃
      {e : Fin h → Fix2 f // Chained (B2 f B) e ∧
        ∀ hh : 0 < h, B (e ⟨h - 1, by omega⟩).1 (f (e ⟨h - 1, by omega⟩).1)} where
  toFun d := ⟨fun i => ⟨d.1 ⟨i, by omega⟩, fix2_of_semiconj f d.2.1 _⟩,
    fun i j hij => d.2.2 ⟨i, by omega⟩ ⟨j, by omega⟩ hij,
    fun hh => by
      have hc := d.2.2 ⟨h - 1, by omega⟩ ⟨h, by omega⟩ (by first | omega | (simp only; omega))
      have hs := d.2.1 ⟨h - 1, by omega⟩
      simp only [Fin.revPerm_apply] at hs
      have e : Fin.rev (⟨h - 1, by omega⟩ : Fin (2 * h)) = ⟨h, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      rw [e] at hs
      rw [← hs]
      exact hc⟩
  invFun e := ⟨fun j => if hj : j.val < h then (e.1 ⟨j, hj⟩).1
      else f (e.1 ⟨2 * h - 1 - j, by omega⟩).1, by
    intro j
    have hjl := j.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    by_cases hj : j.val < h
    · rw [dite_eq_right (by omega), dite_eq_left hj]
      congr 3
      refine congrArg (fun k => e.1 k) (Fin.mk.inj_iff.mpr ?_)
      omega
    · rw [dite_eq_left (by omega), dite_eq_right hj, (e.1 _).2]
      congr 2
      refine congrArg (fun k => e.1 k) (Fin.mk.inj_iff.mpr ?_)
      omega, by
    intro i j hij
    dsimp only
    have hi := i.isLt
    by_cases hjh : j.val < h
    · rw [dite_eq_left (by omega), dite_eq_left hjh]
      exact e.2.1 _ _ hij
    · by_cases hih : i.val < h
      · rw [dite_eq_left hih, dite_eq_right hjh]
        have hi' : i.val = h - 1 := by omega
        have := e.2.2 (by omega)
        have k1 : (⟨i.val, hih⟩ : Fin h) = ⟨h - 1, by omega⟩ := Fin.mk.inj_iff.mpr hi'
        have k2 : (⟨2 * h - 1 - j.val, by omega⟩ : Fin h) = ⟨h - 1, by omega⟩ :=
          Fin.mk.inj_iff.mpr (by omega)
        rw [k1, k2]
        exact this
      · rw [dite_eq_right hih, dite_eq_right hjh]
        apply hB
        exact e.2.1 _ _ (by first | omega | (simp only; omega))⟩
  left_inv d := by
    apply Subtype.ext
    funext j
    simp only
    by_cases hj : j.val < h
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj]
      have hs := d.2.1 ⟨2 * h - 1 - j, by omega⟩
      simp only [Fin.revPerm_apply] at hs
      exact hs.symm.trans (congrArg d.1 (Fin.ext (by simp only [Fin.val_rev]; omega)))
  right_inv e := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    simp only
    rw [dite_eq_left i.isLt]

/-- **The lower half, odd length**: the middle term is fixed by `f`. -/
def revHalfOdd (hB : ∀ x y, B x y → B (f y) (f x)) (h : ℕ) :
    {d : Fin (2 * h + 1) → Y // Semiconj d Fin.revPerm f ∧ Chained B d} ≃
      {e : Fin (h + 1) → Fix2 f // Chained (B2 f B) e ∧ f (e (Fin.last h)).1 = (e (Fin.last h)).1} where
  toFun d := ⟨fun i => ⟨d.1 ⟨i, by omega⟩, fix2_of_semiconj f d.2.1 _⟩,
    fun i j hij => d.2.2 ⟨i, by omega⟩ ⟨j, by omega⟩ hij, by
      have hs := d.2.1 ⟨h, by omega⟩
      simp only [Fin.revPerm_apply] at hs
      have e : Fin.rev (⟨h, by omega⟩ : Fin (2 * h + 1)) = ⟨h, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      rw [e] at hs
      exact hs.symm⟩
  invFun e := ⟨fun j => if hj : j.val ≤ h then (e.1 ⟨j, by omega⟩).1
      else f (e.1 ⟨2 * h - j, by omega⟩).1, by
    intro j
    have hjl := j.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    by_cases hj : j.val ≤ h
    · by_cases hm : j.val = h
      · rw [dite_eq_left (by omega), dite_eq_left hj]
        have hl : (⟨2 * h + 1 - (j + 1), by omega⟩ : Fin (h + 1)) = Fin.last h :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        have hl' : (⟨j, by omega⟩ : Fin (h + 1)) = Fin.last h :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hl, hl', e.2.2]
      · rw [dite_eq_right (by omega), dite_eq_left hj]
        congr 3
        refine congrArg (fun k => e.1 k) (Fin.mk.inj_iff.mpr ?_)
        omega
    · rw [dite_eq_left (by omega), dite_eq_right hj, (e.1 _).2]
      congr 2
      refine congrArg (fun k => e.1 k) (Fin.mk.inj_iff.mpr ?_)
      omega, by
    intro i j hij
    dsimp only
    have hi := i.isLt
    have hjl := j.isLt
    by_cases hjh : j.val ≤ h
    · rw [dite_eq_left (by omega), dite_eq_left hjh]
      exact e.2.1 _ _ hij
    · by_cases hih : i.val ≤ h
      · rw [dite_eq_left hih, dite_eq_right hjh]
        have hi' : i.val = h := by omega
        have hc := hB _ _ (e.2.1 ⟨h - 1, by omega⟩ (Fin.last h) (by first | omega | (simp only [Fin.val_last]; omega)))
        have hl : (⟨i, by omega⟩ : Fin (h + 1)) = Fin.last h :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hl, ← e.2.2]
        have k2 : (⟨2 * h - j.val, by omega⟩ : Fin (h + 1)) = ⟨h - 1, by omega⟩ :=
          Fin.mk.inj_iff.mpr (by omega)
        rw [k2]
        exact hc
      · rw [dite_eq_right hih, dite_eq_right hjh]
        apply hB
        exact e.2.1 _ _ (by first | omega | (simp only; omega))⟩
  left_inv d := by
    apply Subtype.ext
    funext j
    simp only
    by_cases hj : j.val ≤ h
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj]
      have hs := d.2.1 ⟨2 * h - j, by omega⟩
      simp only [Fin.revPerm_apply] at hs
      exact hs.symm.trans (congrArg d.1 (Fin.ext (by simp only [Fin.val_rev]; omega)))
  right_inv e := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    simp only
    rw [dite_eq_left (by omega)]

end Strata.Framework
