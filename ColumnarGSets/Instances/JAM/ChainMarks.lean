module

public import ColumnarGSets.Instances.JAM.Chirality
public import ColumnarGSets.Burnside.MarksTable
public import ColumnarGSets.Instances.JAM.Extended

/-!
# Marks of all subgroups on JAM chains, for every number of layers

The table of marks of `X_n` (the marks `β_{X_n}(U)` of every subgroup
`U ≤ G` on the valid `n`-layer chains), for every `n` and every option. It
generalizes the paper's `tab:marks-k2` (BPL and BU, `n = 2`) and is the
input of the orbit-type decomposition (USCI-CF).

## The formula

For any subgroup `H ≤ G = S₃ × ℤ/2` and any row system `R`:

- if `H` keeps the stacking order (`H ≤ G⁺`): `β_{X_n}(H) = β_R(H)^n`;
- otherwise: `β_{X_n}(H) = β_R(H ∩ G⁺)^⌊n/2⌋ · β_R(H)^(n mod 2)`.

This is the generic `mark_chains_eq_chainMarkOf`
(`Alphabets/SubgroupMarks.lean`), which holds for every spec whose layer
group reverses the stack; JAM only supplies `jam_layerAct_rev`. So the whole
table for every `n` is determined by finitely many marks on single rows,
computed here for the ten subgroup classes `U₁, …, U₁₀` (paper
`tab:subgroups`) and the eight options.

## Main definitions

- `Usub Atom o i`: the subgroup `U_{i+1}` of `G` (from the explicit lists of
  `Burnside/SubgroupClasses.lean`).
- `tablePL`, `tableBPL`, `tableBU`, `tableBBU`: the row triples
  `(Uᵢ ≤ G⁺, β_R(Uᵢ), β_R(Uᵢ ∩ G⁺))` (`rowTripleOf`).

## Main results

- `mark_Usub`: `β_{X_n}(Uᵢ) = chainMarkOf (rowTripleOf R Uᵢ) n`, any option.
- `marks_*` for each option: `β_{X_n}(Uᵢ) = chainMarkOf (table i) n` for all
  `i` and all `n`, with the row tables listed explicitly.

## References

- Paper §5.2, `tab:subgroups`, `tab:marks-k2`, `rem:usci-cf`.
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets ColumnarGSets.Burnside

variable {Atom : Type} {o : OptionType}

/-! ## The layer group reverses the stack -/

/-- In JAM, `v` reverses the layers: the hypothesis of the generic formula. -/
lemma jam_layerAct_rev : ∀ (k : ℕ) (t : (jamSpec Atom o).K), t ≠ 1 →
    (jamSpec Atom o).layerAct k t = Fin.revPerm :=
  fun _ t ht => layerAct_of_eq_v ((Z2.eq_one_or_eq_v t).resolve_left ht)

/-! ## The ten subgroup classes as subgroups -/

/-- The explicit lists of `Burnside/SubgroupClasses.lean` are subgroups. -/
theorem subgroupOf_closed : ∀ i : Fin 10, (1 : GZ2) ∈ subgroupOf i ∧
    (∀ a ∈ subgroupOf i, ∀ b ∈ subgroupOf i, a * b ∈ subgroupOf i) ∧
    ∀ a ∈ subgroupOf i, a⁻¹ ∈ subgroupOf i := by
  decide +kernel

/-- The subgroup `U_{i+1}` of `G` (paper `tab:subgroups`). -/
def Usub (Atom : Type) (o : OptionType) (i : Fin 10) : Subgroup (Gs Atom o) :=
  finsetSubgroup (G := Gs Atom o) (subgroupOf i) (subgroupOf_closed i).1
    (subgroupOf_closed i).2.1 (subgroupOf_closed i).2.2

/-! ## Marks on chains, from the row triples -/

section Rows

variable [Fintype Atom] [DecidableEq Atom] (R : RowSystem (jamSpec Atom o)) [DecidablePred (· ∈ R)]

/-- **The mark of every `Uᵢ` on the chains**, for every `n`, from the row
data (the generic `mark_chains_eq_chainMarkOf`). -/
theorem mark_Usub (i : Fin 10) (n : ℕ) :
    mark (Usub Atom o i) (R.chains n) =
      chainMarkOf (rowTripleOf R (subgroupOf i : Finset (Gs Atom o))) n :=
  mark_chains_eq_chainMarkOf R jam_layerAct_rev _ _ (fun _ => Iff.rfl) n

end Rows

/-! ## The tables

Four distinct tables occur among the eight options. Each entry is
`(Uᵢ ≤ G⁺, β_R(Uᵢ), β_R(Uᵢ ∩ G⁺))`, and `β_{X_n}(Uᵢ) = chainMarkOf (table i) n`.
Each option's rows are the orbit of one base row (as in
`Enumeration.lean`, `Extended.lean`), so the entries are computed on the
group (`rowTripleOf_eq_orbit`) and checked by the kernel. -/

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

theorem rowTriple_PL : ∀ i, rowTripleOf plRows (subgroupOf i : Finset (Gs _ _)) = tablePL i := fun i =>
  (rowTripleOf_eq_orbit plRows (mkRow .zero (.pos ()) (.pos ()) : (jamSpec Unit .planar).Row)
    (mem_generated_single _) _).trans (by revert i; decide +kernel)
theorem rowTriple_BPL : ∀ i, rowTripleOf bplRows (subgroupOf i : Finset (Gs _ _)) = tableBPL i := fun i =>
  (rowTripleOf_eq_orbit bplRows (mkRow .zero (.pos 0) (.pos 1) : (jamSpec (Fin 2) .planar).Row)
    (mem_generated_single _) _).trans (by revert i; decide +kernel)
theorem rowTriple_BU : ∀ i, rowTripleOf buRows (subgroupOf i : Finset (Gs _ _)) = tableBU i := fun i =>
  (rowTripleOf_eq_orbit buRows (mkRow .zero (.pos 0) (.neg 0) : (jamSpec (Fin 2) .buckled).Row)
    (mem_generated_single _) _).trans (by revert i; decide +kernel)
theorem rowTriple_BBU : ∀ i, rowTripleOf bbuRows (subgroupOf i : Finset (Gs _ _)) = tableBBU i := fun i =>
  (rowTripleOf_eq_orbit bbuRows (mkRow .zero (.pos 0) (.neg 1) : (jamSpec (Fin 2) .buckled).Row)
    (mem_generated_single _) _).trans (by revert i; decide +kernel)
theorem rowTriple_opt5 : ∀ i, rowTripleOf opt5Rows (subgroupOf i : Finset (Gs _ _)) = tableBPL i := fun i =>
  (rowTripleOf_eq_orbit opt5Rows (mkRow .zero (.fixed 0) (.pair 1 1) : (jamSpec (Fin 2) .planar).Row)
    (mem_generated_single _) _).trans (by revert i; decide +kernel)
theorem rowTriple_opt6 : ∀ i, rowTripleOf opt6Rows (subgroupOf i : Finset (Gs _ _)) = tableBU i := fun i =>
  (rowTripleOf_eq_orbit opt6Rows (mkRow (.fixed 0) (.pos 1) (.neg 1) : (jamSpec (Fin 2) .buckled).Row)
    (mem_generated_single _) _).trans (by revert i; decide +kernel)
theorem rowTriple_opt7 : ∀ i, rowTripleOf opt7Rows (subgroupOf i : Finset (Gs _ _)) = tableBBU i := fun i =>
  (rowTripleOf_eq_orbit opt7Rows (mkRow .zero (.fixed 0) (.pair 1 2) : (jamSpec (Fin 3) .buckled).Row)
    (mem_generated_single _) _).trans (by revert i; decide +kernel)
theorem rowTriple_opt8 : ∀ i, rowTripleOf opt8Rows (subgroupOf i : Finset (Gs _ _)) = tableBBU i := fun i =>
  (rowTripleOf_eq_orbit opt8Rows (mkRow (.fixed 0) (.pos 1) (.neg 2) : (jamSpec (Fin 3) .buckled).Row)
    (mem_generated_single _) _).trans (by revert i; decide +kernel)

/-! ## The table of marks of `X_n`, for every `n` -/

variable (i : Fin 10) (n : ℕ)

theorem marks_PL : mark (Usub Unit .planar i) (plRows.chains n) = chainMarkOf (tablePL i) n := by
  rw [mark_Usub, rowTriple_PL]
theorem marks_BPL :
    mark (Usub (Fin 2) .planar i) (bplRows.chains n) = chainMarkOf (tableBPL i) n := by
  rw [mark_Usub, rowTriple_BPL]
theorem marks_BU :
    mark (Usub (Fin 2) .buckled i) (buRows.chains n) = chainMarkOf (tableBU i) n := by
  rw [mark_Usub, rowTriple_BU]
theorem marks_BBU :
    mark (Usub (Fin 2) .buckled i) (bbuRows.chains n) = chainMarkOf (tableBBU i) n := by
  rw [mark_Usub, rowTriple_BBU]
theorem marks_opt5 :
    mark (Usub (Fin 2) .planar i) (opt5Rows.chains n) = chainMarkOf (tableBPL i) n := by
  rw [mark_Usub, rowTriple_opt5]
theorem marks_opt6 :
    mark (Usub (Fin 2) .buckled i) (opt6Rows.chains n) = chainMarkOf (tableBU i) n := by
  rw [mark_Usub, rowTriple_opt6]
theorem marks_opt7 :
    mark (Usub (Fin 3) .buckled i) (opt7Rows.chains n) = chainMarkOf (tableBBU i) n := by
  rw [mark_Usub, rowTriple_opt7]
theorem marks_opt8 :
    mark (Usub (Fin 3) .buckled i) (opt8Rows.chains n) = chainMarkOf (tableBBU i) n := by
  rw [mark_Usub, rowTriple_opt8]

end ColumnarGSets.Instances.JAM
