# ADR 0009: Explicit subgroup conjugacy classes as `Finset` literals

## Status
Accepted

## Context

The paper (§5, Lemma 5.2) classifies the 12 elements of `G = S₃ × ℤ/2`
into 6 conjugacy classes:

| Class | Representative | Size | Order |
|---|---|---|---|
| `e` | `(1, 1)` | 1 | 1 |
| `v` | `(1, v)` | 1 | 2 |
| `τ` | `(τ, 1)` | 3 | 2 |
| `τv` | `(τ, v)` | 3 | 2 |
| `ω` | `(ω, 1)` | 2 | 3 |
| `ωv` | `(ω, v)` | 2 | 3 |

where `τ` is a transposition in `S₃` and `ω` is a 3-cycle.

The natural formalization of "conjugacy class of `g`" is:

```lean
noncomputable def conjClass (g : G) : Finset G :=
  (Finset.univ : Finset G).image (fun h => h * g * h⁻¹)
```

**The problem**: `Finset.univ.image` is `noncomputable` (uses
`Classical.choice`). This blocks `native_decide` on the class sizes and on
the union/disjointness lemmas.

**Alternatives considered**:

1. **Keep `conjClass` and mark everything `noncomputable`.** Rejected:
   blocks `native_decide` on the class sizes.
2. **Compute the classes by brute force in the proof.** Rejected: same
   problem (`Finset.univ.image` is `noncomputable`).
3. **Write the classes explicitly as `Finset` literals.** Accepted.

## Decision

Write the 6 conjugacy classes as **explicit `Finset` literals**:

```lean
def classE : Finset GZ2 := {repE}
def classV : Finset GZ2 := {repV}
def classTau : Finset GZ2 := {(pSwap01, 1), (pSwap02, 1), (pSwap12, 1)}
def classTauV : Finset GZ2 := {(pSwap01, ofAdd 1), ...}
def classOmega : Finset GZ2 := {(pCyc, 1), (pCycInv, 1)}
def classOmegaV : Finset GZ2 := {(pCyc, ofAdd 1), (pCycInv, ofAdd 1)}
```

Then the class sizes, disjointness, and union-to-`univ` are verified by
`native_decide`:

```lean
lemma card_classE : classE.card = 1 := by native_decide
lemma card_classV : classV.card = 1 := by native_decide
lemma card_classTau : classTau.card = 3 := by native_decide
-- ...
lemma union_classes_eq_univ :
    classE ∪ classV ∪ classTau ∪ classTauV ∪ classOmega ∪ classOmegaV
      = (Finset.univ : Finset GZ2) := by native_decide
```

## Consequences

### Positive

- `native_decide` works on all class-theoretic lemmas.
- The classes are explicit: the reader can see exactly which elements
  belong to each class, without needing to compute conjugates.
- The 6 classes are human-readable and match the paper's `tab:fixed`.

### Negative

- The explicit classes must be **complete and correct**. If one element is
  missing or misplaced, the union-to-`univ` lemma fails, and the error is
  detected by `native_decide` (good), but the fix requires manual editing.
- The `conjClass` function is not used. It is kept as documentation
  (a `noncomputable def` with a comment explaining the correspondence).

### Neutral

- For `G = S₃ × ℤ/2`, the group is small (12 elements), so brute-force
  enumeration is feasible. For larger groups, the explicit-literal
  approach would not scale; a computational `conjClass` would be needed.

## References

- Paper §5, Lemma 5.2, `tab:fixed`.
- `ColumnarGSets/Burnside/SubgroupClasses.lean` (implementation).
- Related: [ADR-0010](0010-marks-tab-fixed.md).
