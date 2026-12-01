module

public import ColumnarGSets.Instances.JAM.Chirality
public import ColumnarGSets.Burnside.MarksTable
public meta import ColumnarGSets.Burnside.MarksTable
public meta import ColumnarGSets.Instances.JAM.Chirality
public meta import ColumnarGSets.Instances.JAM.Extended

/-!
# Marks of all subgroups on JAM chains, for every number of layers

The table of marks of `X_n` (the marks `β_{X_n}(U)` of every subgroup
`U ≤ G` on the valid `n`-layer chains), for every `n` and every option. It
generalizes the paper's `tab:marks-k2` (BPL and BU, `n = 2`) and is the
input of the orbit-type decomposition (USCI-CF).

## The formula

For any subgroup `H ≤ G = S₃ × ℤ/2` and any row system `R`:

- if `H` keeps the stacking order (`H ≤ G⁺`): `β_{X_n}(H) = β_R(H)^n`;
- otherwise: `β_{X_n}(H) = β_R(H ∩ G⁺)^⌊n/2⌋ · β_R(H)^(n mod 2)`

(`mark_chains_proper`, `mark_chains_improper`): the layers pair up under
the reversal, and when `n` is odd the middle layer must be fixed by all of
`H`. So the whole table for every `n` is determined by finitely many marks
on single rows, computed here for the ten subgroup classes
`U₁, …, U₁₀` (paper `tab:subgroups`) and the eight options.

## Main definitions

- `Usub Atom o i`: the subgroup `U_{i+1}` of `G` (from the explicit lists of
  `Burnside/SubgroupClasses.lean`).
- `rowMark R U`: the number of valid rows fixed by all elements of `U`.
- `chainMark t n`: the mark on `n`-layer chains from a row triple
  `t = (H ≤ G⁺, β_R(H), β_R(H ∩ G⁺))`.

## Main results

- `mark_chains_proper`, `mark_chains_improper`: the formula, for any
  subgroup.
- `marks_*` for each option: `β_{X_n}(Uᵢ) = chainMark (table i) n` for all `i`
  and all `n`, with the row tables listed explicitly.

## References

- Paper §5.2, `tab:subgroups`, `tab:marks-k2`, `rem:usci-cf`.
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets ColumnarGSets.Burnside

variable {Atom : Type} {o : OptionType}

/-! ## The formula for any subgroup -/

section Formula

variable [Fintype Atom] [DecidableEq Atom] (R : RowSystem (jamSpec Atom o)) (n : ℕ)

omit [Fintype Atom] [DecidableEq Atom] in
/-- **Proper subgroups**: if `H` keeps the stacking order, a chain is fixed
iff each of its rows is. -/
theorem mark_chains_proper (H : Subgroup (Gs Atom o)) (hH : ∀ h ∈ H, h.2 = 1) :
    mark H (R.chains n) = mark H R ^ n :=
  mark_chains_of_trivial R n H fun h hh => layerAct_of_eq_one (hH h hh)

omit [Fintype Atom] [DecidableEq Atom] in
/-- **Improper subgroups**: if some `h₀ ∈ H` reverses the stacking order,
the layers pair up, and for odd `n` the middle layer is fixed by all of `H`. -/
theorem mark_chains_improper (H : Subgroup (Gs Atom o)) {h₀ : Gs Atom o} (h₀H : h₀ ∈ H)
    (hv : h₀.2 ≠ 1) :
    mark H (R.chains n) = mark (H ⊓ properSub Atom o) R ^ (n / 2) * mark H R ^ (n % 2) := by
  have hv' : h₀.2 = Z2.v := (Z2.eq_one_or_eq_v h₀.2).resolve_left hv
  rw [mark_chains_of_rev_all R h₀H (layerAct_of_eq_v hv')
    (fun h _ => (Z2.eq_one_or_eq_v h.2).imp layerAct_of_eq_one layerAct_of_eq_v)]
  rcases lt_or_ge n 2 with hn | hn
  · rw [show n / 2 = 0 by omega, pow_zero, pow_zero]
  · have hk : keepPart (S := jamSpec Atom o) n H = H ⊓ properSub Atom o := by
      ext h
      rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_layerKer, mem_properSub]
      refine and_congr_right fun _ => ⟨fun hk => ?_, layerAct_of_eq_one⟩
      rcases Z2.eq_one_or_eq_v h.2 with h1 | hv''
      · exact h1
      · exact absurd ((layerAct_of_eq_v hv'').symm.trans hk) (revPerm_ne_one hn)
    rw [hk]

end Formula

/-! ## The ten subgroup classes as subgroups -/

/-- The explicit lists of `Burnside/SubgroupClasses.lean` are subgroups. -/
theorem subgroupOf_closed : ∀ i : Fin 10, (1 : GZ2) ∈ subgroupOf i ∧
    (∀ a ∈ subgroupOf i, ∀ b ∈ subgroupOf i, a * b ∈ subgroupOf i) ∧
    ∀ a ∈ subgroupOf i, a⁻¹ ∈ subgroupOf i := by
  native_decide

/-- The subgroup `U_{i+1}` of `G` (paper `tab:subgroups`). -/
def Usub (Atom : Type) (o : OptionType) (i : Fin 10) : Subgroup (Gs Atom o) :=
  finsetSubgroup (G := Gs Atom o) (subgroupOf i) (subgroupOf_closed i).1
    (subgroupOf_closed i).2.1 (subgroupOf_closed i).2.2

/-! ## Marks on rows, by computation -/

section Rows

variable [Fintype Atom] [DecidableEq Atom] (R : RowSystem (jamSpec Atom o)) [DecidablePred (· ∈ R)]

/-- The number of valid rows fixed by every element of `U`. -/
def rowMark (U : Finset (Gs Atom o)) : ℕ :=
  (Finset.univ.filter fun w : (jamSpec Atom o).Row => w ∈ R ∧ ∀ h ∈ U, h • w = w).card

lemma mark_eq_rowMark (H : Subgroup (Gs Atom o)) (U : Finset (Gs Atom o))
    (hU : ∀ g, g ∈ H ↔ g ∈ U) : mark H R = rowMark R U := by
  rw [rowMark, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun w => ⟨w.1.1, w.1.2, fun h hh =>
        congrArg Subtype.val (w.2 h ((hU h).2 hh))⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, fun h hh => Subtype.ext (w.2.2 h ((hU h).1 hh))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The row data of `Uᵢ`: whether it is proper, its mark, and the mark of its
proper part. -/
def rowTriple (i : Fin 10) : Bool × ℕ × ℕ :=
  (decide (∀ h ∈ (subgroupOf i : Finset (Gs Atom o)), h.2 = 1),
    rowMark R (subgroupOf i : Finset (Gs Atom o)),
    rowMark R ((subgroupOf i : Finset (Gs Atom o)).filter (·.2 = 1)))

/-- The mark on `n`-layer chains from a row triple. -/
def chainMark (t : Bool × ℕ × ℕ) (n : ℕ) : ℕ :=
  if t.1 then t.2.1 ^ n else t.2.2 ^ (n / 2) * t.2.1 ^ (n % 2)

/-- **The mark of every `Uᵢ` on the chains**, for every `n`, from the row
data. -/
theorem mark_Usub (i : Fin 10) (n : ℕ) :
    mark (Usub Atom o i) (R.chains n) = chainMark (rowTriple R i) n := by
  by_cases hp : ∀ h ∈ (subgroupOf i : Finset (Gs Atom o)), h.2 = 1
  · rw [mark_chains_proper R n _ fun h hh => hp h hh,
      mark_eq_rowMark R (Usub Atom o i) _ fun _ => Iff.rfl]
    unfold chainMark rowTriple
    rw [decide_eq_true hp]
    rfl
  · push Not at hp
    obtain ⟨h₀, h₀U, hv⟩ := hp
    rw [mark_chains_improper R n _ h₀U hv]
    unfold chainMark rowTriple
    have hd : decide (∀ h ∈ (subgroupOf i : Finset (Gs Atom o)), h.2 = 1) = false :=
      decide_eq_false fun h => hv (h h₀ h₀U)
    rw [mark_eq_rowMark R (Usub Atom o i) _ fun _ => Iff.rfl,
      mark_eq_rowMark R (Usub Atom o i ⊓ properSub Atom o)
        ((subgroupOf i : Finset (Gs Atom o)).filter (·.2 = 1)) fun g => by
        rw [Subgroup.mem_inf, mem_properSub]
        exact (Finset.mem_filter (s := (subgroupOf i : Finset (Gs Atom o)))
          (p := fun x : Gs Atom o => x.2 = 1)).symm]
    rw [hd]
    rfl

end Rows

/-! ## The tables

Four distinct tables occur among the eight options. Each entry is
`(Uᵢ ≤ G⁺, β_R(Uᵢ), β_R(Uᵢ ∩ G⁺))`, and `β_{X_n}(Uᵢ) = chainMark (table i) n`. -/

/-- PL. -/
def tablePL : Fin 10 → Bool × ℕ × ℕ :=
  ![(true, 3, 3), (false, 3, 3), (true, 1, 1), (false, 1, 3), (true, 0, 0),
    (false, 1, 1), (true, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0)]

/-- BPL and option 5. -/
def tableBPL : Fin 10 → Bool × ℕ × ℕ :=
  ![(true, 6, 6), (false, 6, 6), (true, 0, 0), (false, 0, 6), (true, 0, 0),
    (false, 0, 0), (true, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0)]

/-- BU and option 6. -/
def tableBU : Fin 10 → Bool × ℕ × ℕ :=
  ![(true, 6, 6), (false, 0, 6), (true, 0, 0), (false, 2, 6), (true, 0, 0),
    (false, 0, 0), (true, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0)]

/-- BBU and options 7, 8. -/
def tableBBU : Fin 10 → Bool × ℕ × ℕ :=
  ![(true, 12, 12), (false, 0, 12), (true, 0, 0), (false, 0, 12), (true, 0, 0),
    (false, 0, 0), (true, 0, 0), (false, 0, 0), (false, 0, 0), (false, 0, 0)]

theorem rowTriple_PL : ∀ i, rowTriple plRows i = tablePL i := by native_decide
theorem rowTriple_BPL : ∀ i, rowTriple bplRows i = tableBPL i := by native_decide
theorem rowTriple_BU : ∀ i, rowTriple buRows i = tableBU i := by native_decide
theorem rowTriple_BBU : ∀ i, rowTriple bbuRows i = tableBBU i := by native_decide
theorem rowTriple_opt5 : ∀ i, rowTriple opt5Rows i = tableBPL i := by native_decide
theorem rowTriple_opt6 : ∀ i, rowTriple opt6Rows i = tableBU i := by native_decide
theorem rowTriple_opt7 : ∀ i, rowTriple opt7Rows i = tableBBU i := by native_decide
theorem rowTriple_opt8 : ∀ i, rowTriple opt8Rows i = tableBBU i := by native_decide

/-! ## The table of marks of `X_n`, for every `n` -/

variable (i : Fin 10) (n : ℕ)

theorem marks_PL : mark (Usub Unit .planar i) (plRows.chains n) = chainMark (tablePL i) n := by
  rw [mark_Usub, rowTriple_PL]
theorem marks_BPL :
    mark (Usub (Fin 2) .planar i) (bplRows.chains n) = chainMark (tableBPL i) n := by
  rw [mark_Usub, rowTriple_BPL]
theorem marks_BU :
    mark (Usub (Fin 2) .buckled i) (buRows.chains n) = chainMark (tableBU i) n := by
  rw [mark_Usub, rowTriple_BU]
theorem marks_BBU :
    mark (Usub (Fin 2) .buckled i) (bbuRows.chains n) = chainMark (tableBBU i) n := by
  rw [mark_Usub, rowTriple_BBU]
theorem marks_opt5 :
    mark (Usub (Fin 2) .planar i) (opt5Rows.chains n) = chainMark (tableBPL i) n := by
  rw [mark_Usub, rowTriple_opt5]
theorem marks_opt6 :
    mark (Usub (Fin 2) .buckled i) (opt6Rows.chains n) = chainMark (tableBU i) n := by
  rw [mark_Usub, rowTriple_opt6]
theorem marks_opt7 :
    mark (Usub (Fin 3) .buckled i) (opt7Rows.chains n) = chainMark (tableBBU i) n := by
  rw [mark_Usub, rowTriple_opt7]
theorem marks_opt8 :
    mark (Usub (Fin 3) .buckled i) (opt8Rows.chains n) = chainMark (tableBBU i) n := by
  rw [mark_Usub, rowTriple_opt8]

end ColumnarGSets.Instances.JAM
