module

public import ColumnarGSets.Alphabets.RowOrbits
public import ColumnarGSets.Instances.JAM.Spec
public meta import ColumnarGSets.Alphabets.RowOrbits
public meta import ColumnarGSets.Instances.JAM.Spec

/-!
# The JAM options as classes of token multisets (Theorem B for JAM)

JAM is fully symmetric (`P = S₃`), so by `sameOrbit_iff_tokens` a row
orbit is determined by the multiset of its three tokens, up to `K`. Each
binary option is a single row orbit, i.e. one `K`-class of token multisets:

| option | token multiset(s) | `K`-class |
|---|---|---|
| PL  | `{0, +j, +j}` | one multiset (planar: `K` acts trivially) |
| BPL | `{0, +j, +k}` | one multiset (planar) |
| BU  | `{0, +j, −j}` | one multiset, fixed by the sign flip |
| BBU | `{0, +j, −k}`, `{0, −j, +k}` | two multisets, exchanged by the sign flip |

The validity rule of each option is therefore a statement about *which
tokens* a layer contains, never about *where* they sit: that is what
`P = S₃` buys. For `P < S_r` (square, rectangular cells) the positions
matter and the classes become `P`-orbits of token tuples.

## Main results

- `plRows_tokens`, `bplRows_tokens`, `buRows_tokens`, `bbuRows_tokens`:
  the rows of each option are exactly the rows with the listed token
  multisets (checked over all rows, `native_decide`).

## References

- Paper Table 1 (the four binary options).
- Local notes `teoria-alfabetos.md` (Theorem B).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Alphabets

theorem plRows_tokens : ∀ w : Fin 3 → Token Unit,
    jamRow Unit .planar w ∈ plRows ↔
      tokens (jamRow Unit .planar w) = ({.zero, .pos (), .pos ()} : Multiset (jamSpec Unit .planar).A) := by
  native_decide

theorem bplRows_tokens : ∀ w : Fin 3 → Token (Fin 2),
    jamRow (Fin 2) .planar w ∈ bplRows ↔
      tokens (jamRow (Fin 2) .planar w) = ({.zero, .pos 0, .pos 1} : Multiset (jamSpec (Fin 2) .planar).A) := by
  native_decide

theorem buRows_tokens : ∀ w : Fin 3 → Token (Fin 2),
    jamRow (Fin 2) .buckled w ∈ buRows ↔
      tokens (jamRow (Fin 2) .buckled w) = ({.zero, .pos 0, .neg 0} : Multiset (jamSpec (Fin 2) .buckled).A) := by
  native_decide

theorem bbuRows_tokens : ∀ w : Fin 3 → Token (Fin 2),
    jamRow (Fin 2) .buckled w ∈ bbuRows ↔
      (tokens (jamRow (Fin 2) .buckled w) = ({.zero, .pos 0, .neg 1} : Multiset (jamSpec (Fin 2) .buckled).A) ∨
       tokens (jamRow (Fin 2) .buckled w) = ({.zero, .neg 0, .pos 1} : Multiset (jamSpec (Fin 2) .buckled).A)) := by
  native_decide

end ColumnarGSets.Instances.JAM
