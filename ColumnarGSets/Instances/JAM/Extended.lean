module

public import ColumnarGSets.Instances.JAM.Enumeration
public import ColumnarGSets.Instances.JAM.RowOrbits

/-!
# Options 5–8: the extended JAM options (TMDC phases)

The four extended options of the paper (`tab:options`, `tab:option-summary`)
use the extended tokens `*x` (an atom in the plane) and `(+x−y)` (two atoms
at one site, above and below). As for options 1–4, each one is given by
one base row and its symmetry class, with no enumeration by hand:

| option | phase | base row | type | atoms |
|---|---|---|---|---|
| 5 | 1H | `[+0, *j, (+k−k)]` | planar | `j, k` |
| 6 | 1T | `[*j, +k, −k]` | buckled | `j, k` |
| 7 | Janus 1H | `[+0, *j, (+k−l)]` | buckled | `j, k, l` |
| 8 | Janus 1T | `[*j, +k, −l]` | buckled | `j, k, l` |

For options 7 and 8 the sign flip of the base row (`[+0, *j, (−k+l)]`,
`[*j, −k, +l]`) is produced by the group; it is not listed.

## Main results

- `card_opt*Rows`: `q = 6, 6, 12, 12` (paper `tab:option-summary`).
- `opt*Rows_tokens`: the rows of each option are exactly the rows with the
  token multisets of the paper's `tab:options` (Theorem B).
- `opt5Rows_sign`: every row of option 5 is fixed by the sign flip, so
  `v` acts as a pure layer flip: option 5 is planar-type although it uses
  the buckled pair `(+k−k)` (paper `rem:option-5`).
- `profile_opt5 = profileBPL`, `profile_opt6 = profileBU`,
  `profile_opt7 = profile_opt8 = profileBBU`: the fixed-point
  distributions coincide with those of options 2, 3 and 4.
- **`card_orbits_opt5` … `card_orbits_opt8`**: Theorem 5.7 for options
  5–8, for all `n ≥ 2`, with the closed forms of BPL, BU, BBU, BBU.

Together with `Instances/JAM/Enumeration.lean`, the eight canonical
options of `canonJAM` are covered.

## References

- Paper §6 (`def:extended`, `subsec:extended-alphabet`), `tab:options`,
  `tab:option-summary`, `rem:option-5`, Thm 5.7.
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets

/-! ## The four extended options -/

/-- Option 5 (1H): permutations of `[+0, *j, (+k−k)]`, planar. -/
abbrev opt5Rows : RowSystem (jamSpec (Fin 2) .planar) :=
  RowSystem.generated
    (({mkRow .zero (.fixed 0) (.pair 1 1)} : Finset (jamSpec (Fin 2) .planar).Row) : Set _)

/-- Option 6 (1T): permutations of `[*j, +k, −k]`, buckled. -/
abbrev opt6Rows : RowSystem (jamSpec (Fin 2) .buckled) :=
  RowSystem.generated
    (({mkRow (.fixed 0) (.pos 1) (.neg 1)} : Finset (jamSpec (Fin 2) .buckled).Row) : Set _)

/-- Option 7 (Janus 1H): permutations of `[+0, *j, (+k−l)]` and of its
sign flip, buckled. -/
abbrev opt7Rows : RowSystem (jamSpec (Fin 3) .buckled) :=
  RowSystem.generated
    (({mkRow .zero (.fixed 0) (.pair 1 2)} : Finset (jamSpec (Fin 3) .buckled).Row) : Set _)

/-- Option 8 (Janus 1T): permutations of `[*j, +k, −l]` and of its sign
flip, buckled. -/
abbrev opt8Rows : RowSystem (jamSpec (Fin 3) .buckled) :=
  RowSystem.generated
    (({mkRow (.fixed 0) (.pos 1) (.neg 2)} : Finset (jamSpec (Fin 3) .buckled).Row) : Set _)

/-! ## Number of valid rows `q` -/

theorem card_opt5Rows : (Finset.univ.filter (· ∈ opt5Rows)).card = 6 :=
  (card_filter_mem_generated_single _).trans (by decide +kernel)
theorem card_opt6Rows : (Finset.univ.filter (· ∈ opt6Rows)).card = 6 :=
  (card_filter_mem_generated_single _).trans (by decide +kernel)
theorem card_opt7Rows : (Finset.univ.filter (· ∈ opt7Rows)).card = 12 :=
  (card_filter_mem_generated_single _).trans (by decide +kernel)
theorem card_opt8Rows : (Finset.univ.filter (· ∈ opt8Rows)).card = 12 :=
  (card_filter_mem_generated_single _).trans (by decide +kernel)

/-! ## The rows as classes of token multisets (paper `tab:options`) -/

theorem opt5Rows_tokens : ∀ w : Fin 3 → Token (Fin 2),
    jamRow (Fin 2) .planar w ∈ opt5Rows ↔
      tokens (jamRow (Fin 2) .planar w) =
        ({.zero, .fixed 0, .pair 1 1} : Multiset (jamSpec (Fin 2) .planar).A) := fun w =>
  (mem_singleRows_iff_tokens _ _ _ (by decide +kernel) (by decide +kernel) _).trans or_self_iff

theorem opt6Rows_tokens : ∀ w : Fin 3 → Token (Fin 2),
    jamRow (Fin 2) .buckled w ∈ opt6Rows ↔
      tokens (jamRow (Fin 2) .buckled w) =
        ({.fixed 0, .pos 1, .neg 1} : Multiset (jamSpec (Fin 2) .buckled).A) := fun w =>
  (mem_singleRows_iff_tokens _ _ _ (by decide +kernel) (by decide +kernel) _).trans or_self_iff

theorem opt7Rows_tokens : ∀ w : Fin 3 → Token (Fin 3),
    jamRow (Fin 3) .buckled w ∈ opt7Rows ↔
      (tokens (jamRow (Fin 3) .buckled w) =
          ({.zero, .fixed 0, .pair 1 2} : Multiset (jamSpec (Fin 3) .buckled).A) ∨
        tokens (jamRow (Fin 3) .buckled w) =
          ({.zero, .fixed 0, .pair 2 1} : Multiset (jamSpec (Fin 3) .buckled).A)) := fun w =>
  mem_singleRows_iff_tokens _ _ _ (by decide +kernel) (by decide +kernel) _

theorem opt8Rows_tokens : ∀ w : Fin 3 → Token (Fin 3),
    jamRow (Fin 3) .buckled w ∈ opt8Rows ↔
      (tokens (jamRow (Fin 3) .buckled w) =
          ({.fixed 0, .pos 1, .neg 2} : Multiset (jamSpec (Fin 3) .buckled).A) ∨
        tokens (jamRow (Fin 3) .buckled w) =
          ({.fixed 0, .neg 1, .pos 2} : Multiset (jamSpec (Fin 3) .buckled).A)) := fun w =>
  mem_singleRows_iff_tokens _ _ _ (by decide +kernel) (by decide +kernel) _

/-- **Option 5 is planar-type** (paper `rem:option-5`): every one of its
rows is fixed by the sign flip, because `*j` and `(+k−k)` are
sign-invariant. So the buckled `v = sign ∘ flip` and the planar
`v = flip` act in the same way on its chains. -/
theorem opt5Rows_sign : ∀ w : Fin 3 → Token (Fin 2),
    jamRow (Fin 2) .planar w ∈ opt5Rows → (fun j => Token.sign (w j)) = w := by
  have key : ∀ a < 12, ∀ j : Fin 3,
      Token.sign ((jamRow (Fin 2) .planar).symm ((jamElt a : (jamSpec (Fin 2) .planar).P × _) •
        jamRow (Fin 2) .planar (mkRow .zero (.fixed 0) (.pair 1 1))) j) =
      (jamRow (Fin 2) .planar).symm ((jamElt a : (jamSpec (Fin 2) .planar).P × _) •
        jamRow (Fin 2) .planar (mkRow .zero (.fixed 0) (.pair 1 1))) j := by
    decide +kernel
  intro w hw
  obtain ⟨a, ha, h⟩ := (mem_generated_single_iff _ _).1 hw
  have h' : (jamRow (Fin 2) .planar).symm ((jamElt a : (jamSpec (Fin 2) .planar).P × _) •
      jamRow (Fin 2) .planar (mkRow .zero (.fixed 0) (.pair 1 1))) = w := h
  funext j
  have := key a ha j
  rw [h'] at this
  exact this

/-! ## Profiles and Theorem 5.7 for options 5–8 -/

theorem profile_opt5 :
    (Finset.univ : Finset (Gs (Fin 2) .planar)).val.map (profile opt5Rows) = profileBPL :=
  (profile_eq_orbit opt5Rows (mkRow .zero (.fixed 0) (.pair 1 1) : (jamSpec (Fin 2) .planar).Row)
    (mem_generated_single _)).trans (by decide +kernel)

theorem profile_opt6 :
    (Finset.univ : Finset (Gs (Fin 2) .buckled)).val.map (profile opt6Rows) = profileBU :=
  (profile_eq_orbit opt6Rows (mkRow (.fixed 0) (.pos 1) (.neg 1) : (jamSpec (Fin 2) .buckled).Row)
    (mem_generated_single _)).trans (by decide +kernel)

theorem profile_opt7 :
    (Finset.univ : Finset (Gs (Fin 3) .buckled)).val.map (profile opt7Rows) = profileBBU :=
  (profile_eq_orbit opt7Rows (mkRow .zero (.fixed 0) (.pair 1 2) : (jamSpec (Fin 3) .buckled).Row)
    (mem_generated_single _)).trans (by decide +kernel)

theorem profile_opt8 :
    (Finset.univ : Finset (Gs (Fin 3) .buckled)).val.map (profile opt8Rows) = profileBBU :=
  (profile_eq_orbit opt8Rows (mkRow (.fixed 0) (.pos 1) (.neg 2) : (jamSpec (Fin 3) .buckled).Row)
    (mem_generated_single _)).trans (by decide +kernel)

/-- **Theorem 5.7, option 5 (1H), for all `n ≥ 2`**: the BPL closed form. -/
theorem card_orbits_opt5 (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .planar) (opt5Rows.chains n))) * 12 =
      Burnside.closedFormNumBPL n :=
  card_orbits_of_profileBPL _ profile_opt5 n hn

/-- **Theorem 5.7, option 6 (1T), for all `n ≥ 2`**: the BU closed form. -/
theorem card_orbits_opt6 (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (opt6Rows.chains n))) * 12 =
      Burnside.closedFormNumBU n :=
  card_orbits_of_profileBU _ profile_opt6 n hn

/-- **Theorem 5.7, option 7 (Janus 1H), for all `n ≥ 2`**: the BBU closed form. -/
theorem card_orbits_opt7 (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 3) .buckled) (opt7Rows.chains n))) * 12 =
      Burnside.closedFormNumBBU n :=
  card_orbits_of_profileBBU _ profile_opt7 n hn

/-- **Theorem 5.7, option 8 (Janus 1T), for all `n ≥ 2`**: the BBU closed form. -/
theorem card_orbits_opt8 (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 3) .buckled) (opt8Rows.chains n))) * 12 =
      Burnside.closedFormNumBBU n :=
  card_orbits_of_profileBBU _ profile_opt8 n hn

end ColumnarGSets.Instances.JAM
