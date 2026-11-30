module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cycles: counting maps that intertwine a permutation with a map

Let `τ` be a permutation of a finite type `ι` and `f : Y → Y` any map.
A map `c : ι → Y` with `c ∘ τ = f ∘ c` (`Function.Semiconj c τ f`) is
determined, on each cycle of `τ`, by its value `y` at one point of the
cycle; the only constraint is that `f^[L] y = y`, where `L` is the length
of the cycle. Hence

  `#{c | c ∘ τ = f ∘ c} = ∏ over the cycles O of τ of #{y | f^[|O|] y = y}`.

This is the combinatorial heart of the fixed-point formula for columnar
`G`-sets (`Framework/FixedPoints.lean`): there `ι` is the set of layers,
`τ` the action of `t ∈ K` on them, `Y` the valid rows, and `f` the action
of `(p, t)` on a row. It is the route to the paper's Theorem 5.7 for all
`n` (ROADMAP §A).

## Main definitions

- `cycleRep τ O`: a chosen point of the cycle `O`.
- `cycleExp τ i`: an exponent `n` with `τ^[n] (cycleRep τ ⟦i⟧) = i`.

## Main results

- `iterate_eq_of_iterate_eq`: if `τ^[a] r = τ^[b] r` and `y` is fixed by
  `f^[period of r]`, then `f^[a] y = f^[b] y`.
- `semiconjEquiv`: `{c // Semiconj c τ f} ≃ Π O, {y // f^[|O|] y = y}`.
- **`card_semiconj`**: the product formula, with `Nat.card`.

## References

- Paper §5, `lem:fixed`, `tab:fixed`, Thm 5.7 (`thm:closed`).
- [ADR-0015](../../docs/adr/0015-columnar-spec-general-site-group.md).
-/

@[expose] public section

namespace ColumnarGSets.Framework

open Function Equiv

variable {ι Y : Type*} [Finite ι] (τ : Perm ι) (f : Y → Y)

/-- The cycles of `τ`, as a quotient of `ι`. -/
abbrev Cycles : Type _ := Quotient (Perm.SameCycle.setoid τ)

/-- There are finitely many cycles (Mathlib has no computable instance). -/
noncomputable instance : Fintype (Cycles τ) := Fintype.ofFinite _

/-- A chosen point of each cycle. -/
noncomputable def cycleRep (O : Cycles τ) : ι := O.out

omit [Finite ι] in
lemma sameCycle_cycleRep (i : ι) :
    τ.SameCycle (cycleRep τ (⟦i⟧ : Cycles τ)) i :=
  Quotient.mk_out (s := Perm.SameCycle.setoid τ) i

/-- An exponent reaching `i` from the chosen point of its cycle. -/
noncomputable def cycleExp (i : ι) : ℕ :=
  Classical.choose (sameCycle_cycleRep τ i).exists_nat_pow_eq

lemma iterate_cycleExp (i : ι) :
    τ^[cycleExp τ i] (cycleRep τ (⟦i⟧ : Cycles τ)) = i := by
  rw [← Perm.coe_pow]
  exact Classical.choose_spec (sameCycle_cycleRep τ i).exists_nat_pow_eq

lemma minimalPeriod_pos (r : ι) : 0 < minimalPeriod τ r :=
  minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts r)

variable {τ f}

/-- Exponents that reach the same point of a cycle act in the same way on
a point fixed by `f^[period]`. -/
lemma iterate_eq_of_iterate_eq {r : ι} {a b : ℕ} (hτ : τ^[a] r = τ^[b] r) {y : Y}
    (hy : f^[minimalPeriod τ r] y = y) : f^[a] y = f^[b] y := by
  have hpos := minimalPeriod_pos τ r
  rw [← iterate_mod_minimalPeriod_eq (n := a), ← iterate_mod_minimalPeriod_eq (n := b)] at hτ
  have hmod : a % minimalPeriod τ r = b % minimalPeriod τ r :=
    (iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)).1 hτ
  have hp : IsPeriodicPt f (minimalPeriod τ r) y := hy
  rw [← hp.iterate_mod_apply a, ← hp.iterate_mod_apply b, hmod]

variable (τ f)

/-- A map intertwining `τ` and `f` is the same as a choice, on each cycle
`O`, of a point fixed by `f^[|O|]`. -/
noncomputable def semiconjEquiv :
    {c : ι → Y // Semiconj c τ f} ≃
      ((O : Cycles τ) → {y : Y // f^[minimalPeriod τ (cycleRep τ O)] y = y}) where
  toFun c O := ⟨c.1 (cycleRep τ O), by
    rw [← (c.2.iterate_right _) (cycleRep τ O), iterate_minimalPeriod]⟩
  invFun w := ⟨fun i => f^[cycleExp τ i] (w ⟦i⟧).1, by
    intro i
    have hcls : (⟦τ i⟧ : Cycles τ) = ⟦i⟧ :=
      Quotient.sound (Perm.SameCycle.refl τ i).apply_right.symm
    show f^[cycleExp τ (τ i)] (w ⟦τ i⟧).1 = f (f^[cycleExp τ i] (w ⟦i⟧).1)
    have hτi := iterate_cycleExp τ (τ i)
    revert hτi
    generalize cycleExp τ (τ i) = a
    rw [hcls]
    intro hτi
    rw [← iterate_succ_apply' f]
    apply iterate_eq_of_iterate_eq _ (w ⟦i⟧).2
    rw [hτi, iterate_succ_apply', iterate_cycleExp]⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    show f^[cycleExp τ i] (c.1 (cycleRep τ ⟦i⟧)) = c.1 i
    rw [← (c.2.iterate_right _) (cycleRep τ ⟦i⟧), iterate_cycleExp]
  right_inv w := by
    funext O
    apply Subtype.ext
    show f^[cycleExp τ (cycleRep τ O)] (w ⟦cycleRep τ O⟧).1 = (w O).1
    have h := iterate_cycleExp τ (cycleRep τ O)
    revert h
    generalize cycleExp τ (cycleRep τ O) = a
    have hO : (⟦cycleRep τ O⟧ : Cycles τ) = O := Quotient.out_eq O
    rw [hO]
    intro h
    have := iterate_eq_of_iterate_eq (a := a) (b := 0) (by rw [h]; rfl) (w O).2
    exact this

/-- **Counting intertwining maps by cycles**:
`#{c | c ∘ τ = f ∘ c} = ∏ over the cycles O of τ of #{y | f^[|O|] y = y}`. -/
theorem card_semiconj :
    Nat.card {c : ι → Y // Semiconj c τ f} =
      ∏ O : Cycles τ, Nat.card {y : Y // f^[minimalPeriod τ (cycleRep τ O)] y = y} := by
  rw [Nat.card_congr (semiconjEquiv τ f), Nat.card_pi]

end ColumnarGSets.Framework
