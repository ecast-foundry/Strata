module

public import ColumnarGSets.Framework.Filter
public import ColumnarGSets.Instances.JAM.Extended

/-!
# The canonical filter on JAM chains

Applied to the list of **all** valid `n`-layer chains of an option, the
canonical filter (`Framework/Filter.lean`, paper `alg:filter`) keeps one
chain per equivalence class, and therefore returns exactly the number of
inequivalent configurations given by the closed forms of Theorem 5.7.
This ties together the two halves of the paper: the canonical filter
(§4, §7) and the Burnside enumeration (§5).

Any linear order on the tokens can be used (`[LinearOrder (Token Atom)]`):
the filter's output depends on the order, its size does not.

## Main results

- `length_filter_all`: generic, from an orbit count.
- `filter_all_PL`, …, `filter_all_opt8`: for each of the eight options and
  every `n ≥ 2`, `12 · |filter (all valid chains)| = closedFormNum* n`.

## References

- Paper §7, `thm:correct`, Thm 5.7 (`thm:closed`).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework

variable {Atom : Type} {o : OptionType} [Fintype Atom] [LinearOrder (Token Atom)]

/-- The canonical filter applied to all valid chains returns one chain per
orbit. -/
theorem length_filter_all (R : RowSystem (jamSpec Atom o)) (n : ℕ)
    (l : List (R.chains n)) (hl : ∀ x, x ∈ l) {N : ℕ}
    (hN : Nat.card (Quotient (MulAction.orbitRel (Gs Atom o) (R.chains n))) * 12 = N) :
    (filterCanonical (Gs Atom o) l).length * 12 = N := by
  classical
  let _ : Fintype (R.chains n) := Fintype.ofFinite _
  rw [length_filterCanonical hl, hN]

variable (n : ℕ) (hn : 2 ≤ n)
include hn

theorem filter_all_PL [LinearOrder (Token Unit)] (l : List (plRows.chains n)) (hl : ∀ x, x ∈ l) :
    (filterCanonical (Gs Unit .planar) l).length * 12 = Burnside.closedFormNumPL n :=
  length_filter_all _ n l hl (card_orbits_PL n hn)

theorem filter_all_BPL [LinearOrder (Token (Fin 2))] (l : List (bplRows.chains n))
    (hl : ∀ x, x ∈ l) :
    (filterCanonical (Gs (Fin 2) .planar) l).length * 12 = Burnside.closedFormNumBPL n :=
  length_filter_all _ n l hl (card_orbits_BPL n hn)

theorem filter_all_BU [LinearOrder (Token (Fin 2))] (l : List (buRows.chains n))
    (hl : ∀ x, x ∈ l) :
    (filterCanonical (Gs (Fin 2) .buckled) l).length * 12 = Burnside.closedFormNumBU n :=
  length_filter_all _ n l hl (card_orbits_BU n hn)

theorem filter_all_BBU [LinearOrder (Token (Fin 2))] (l : List (bbuRows.chains n))
    (hl : ∀ x, x ∈ l) :
    (filterCanonical (Gs (Fin 2) .buckled) l).length * 12 = Burnside.closedFormNumBBU n :=
  length_filter_all _ n l hl (card_orbits_BBU n hn)

theorem filter_all_opt5 [LinearOrder (Token (Fin 2))] (l : List (opt5Rows.chains n))
    (hl : ∀ x, x ∈ l) :
    (filterCanonical (Gs (Fin 2) .planar) l).length * 12 = Burnside.closedFormNumBPL n :=
  length_filter_all _ n l hl (card_orbits_opt5 n hn)

theorem filter_all_opt6 [LinearOrder (Token (Fin 2))] (l : List (opt6Rows.chains n))
    (hl : ∀ x, x ∈ l) :
    (filterCanonical (Gs (Fin 2) .buckled) l).length * 12 = Burnside.closedFormNumBU n :=
  length_filter_all _ n l hl (card_orbits_opt6 n hn)

theorem filter_all_opt7 [LinearOrder (Token (Fin 3))] (l : List (opt7Rows.chains n))
    (hl : ∀ x, x ∈ l) :
    (filterCanonical (Gs (Fin 3) .buckled) l).length * 12 = Burnside.closedFormNumBBU n :=
  length_filter_all _ n l hl (card_orbits_opt7 n hn)

theorem filter_all_opt8 [LinearOrder (Token (Fin 3))] (l : List (opt8Rows.chains n))
    (hl : ∀ x, x ∈ l) :
    (filterCanonical (Gs (Fin 3) .buckled) l).length * 12 = Burnside.closedFormNumBBU n :=
  length_filter_all _ n l hl (card_orbits_opt8 n hn)

end ColumnarGSets.Instances.JAM
