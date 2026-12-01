module

public import ColumnarGSets.Instances.JAM.Enumeration

/-!
# ClosedForms: the number of configurations of Theorem 5.7

The number of inequivalent `n`-layer configurations of each binary option
is its closed form divided by `12` (`numOrbits_*`, for every `n ≥ 2`), a
corollary of Theorem 5.7 (`card_orbits_*`, Burnside's lemma on the formal
model). The values for `n = 2, …, 8` are `numOrbits_values`:

| `n` | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| PL       | 2 | 4 | 10 | 25 | 70 | 196 | 574 |
| BPL, BU  | 5 | 21 | 120 | 666 | 3960 | 23436 | 140400 |
| BBU      | 16 | 144 | 1776 | 20736 | 249408 | 2985984 | 35838720 |

## History

Until 2026-12-01 this module counted the PL values for `n = 2, …, 8` with
`native_decide`, running the canonical filter `κComputable` over the `3ⁿ`
chains of a separate enumeration (`allFuns`, `chainToNatList`; ADR-0004,
ADR-0008). They are now corollaries of Theorem 5.7.

## References

- Paper §5, Theorem 5.7 (`thm:closed`).
- `Instances/JAM/Enumeration.lean` (`card_orbits_*`),
  `Burnside/Enumeration.lean` (the closed forms).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Burnside

/-- **The number of PL configurations**, for every `n ≥ 2`. -/
theorem numOrbits_PL (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs Unit .planar) (plRows.chains n))) =
      closedFormNumPL n / 12 := by
  rw [← card_orbits_PL n hn, Nat.mul_div_cancel _ (by norm_num)]

/-- **The number of BPL configurations**, for every `n ≥ 2`. -/
theorem numOrbits_BPL (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .planar) (bplRows.chains n))) =
      closedFormNumBPL n / 12 := by
  rw [← card_orbits_BPL n hn, Nat.mul_div_cancel _ (by norm_num)]

/-- **The number of BU configurations**, for every `n ≥ 2`. -/
theorem numOrbits_BU (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (buRows.chains n))) =
      closedFormNumBU n / 12 := by
  rw [← card_orbits_BU n hn, Nat.mul_div_cancel _ (by norm_num)]

/-- **The number of BBU configurations**, for every `n ≥ 2`. -/
theorem numOrbits_BBU (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Gs (Fin 2) .buckled) (bbuRows.chains n))) =
      closedFormNumBBU n / 12 := by
  rw [← card_orbits_BBU n hn, Nat.mul_div_cancel _ (by norm_num)]

/-- The values for `n = 2, …, 8` (BU has the closed form of BPL). -/
theorem numOrbits_values :
    (List.range 7).map (fun k => closedFormNumPL (k + 2) / 12) =
        [2, 4, 10, 25, 70, 196, 574] ∧
      (List.range 7).map (fun k => closedFormNumBPL (k + 2) / 12) =
        [5, 21, 120, 666, 3960, 23436, 140400] ∧
      (List.range 7).map (fun k => closedFormNumBBU (k + 2) / 12) =
        [16, 144, 1776, 20736, 249408, 2985984, 35838720] := by
  decide +kernel

/-- For instance, there are 574 PL configurations with 8 layers. -/
example : Nat.card (Quotient (MulAction.orbitRel (Gs Unit .planar) (plRows.chains 8))) = 574 := by
  rw [numOrbits_PL 8 (by norm_num)]
  decide +kernel

end ColumnarGSets.Instances.JAM
