module

public import ColumnarGSets.Alphabets.RowOrbits
public import ColumnarGSets.Instances.JAM.Spec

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
  multisets. Each option is the orbit of one base row, so by
  `mem_generated_singleton_iff` (JAM is fully symmetric) its rows are those
  with the tokens of the base row or of its sign flip
  (`mem_singleRows_iff_tokens`): two multisets to compute.

## References

- Paper Table 1 (the four binary options).
- Local notes `teoria-alfabetos.md` (Theorem B).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Alphabets ColumnarGSets.Framework

/-- **The rows of one orbit, by tokens**: a row is in the orbit of `b` iff
it has the tokens of `b` or of `v • b`. -/
lemma mem_singleRows_iff_tokens {Atom : Type} [Fintype Atom] [DecidableEq Atom] {o : OptionType}
    (b : (jamSpec Atom o).Row) (M₁ M₂ : Multiset (jamSpec Atom o).A) (h₁ : tokens b = M₁)
    (h₂ : tokens (((1, Z2.v) : (jamSpec Atom o).P × (jamSpec Atom o).K) • b) = M₂)
    (w : (jamSpec Atom o).Row) : w ∈ singleRows b ↔ tokens w = M₁ ∨ tokens w = M₂ := by
  rw [singleRows, Finset.coe_singleton,
    mem_generated_singleton_iff (jamSpec_fullySymmetric Atom o)]
  have h1 : tokens (((1, 1) : (jamSpec Atom o).P × (jamSpec Atom o).K) • b) = M₁ := by
    rw [← h₁]; exact congrArg tokens (one_smul _ b)
  constructor
  · rintro ⟨t, ht⟩
    rcases Z2.eq_one_or_eq_v t with rfl | rfl
    · exact Or.inl (ht.symm.trans h1)
    · exact Or.inr (ht.symm.trans h₂)
  · rintro (h | h)
    · exact ⟨1, h1.trans h.symm⟩
    · exact ⟨Z2.v, h₂.trans h.symm⟩

theorem plRows_tokens : ∀ w : Fin 3 → Token Unit,
    jamRow Unit .planar w ∈ plRows ↔
      tokens (jamRow Unit .planar w) = ({.zero, .pos (), .pos ()} : Multiset (jamSpec Unit .planar).A) := fun w =>
  (mem_singleRows_iff_tokens _ _ _ (by decide +kernel) (by decide +kernel) _).trans or_self_iff

theorem bplRows_tokens : ∀ w : Fin 3 → Token (Fin 2),
    jamRow (Fin 2) .planar w ∈ bplRows ↔
      tokens (jamRow (Fin 2) .planar w) = ({.zero, .pos 0, .pos 1} : Multiset (jamSpec (Fin 2) .planar).A) := fun w =>
  (mem_singleRows_iff_tokens _ _ _ (by decide +kernel) (by decide +kernel) _).trans or_self_iff

theorem buRows_tokens : ∀ w : Fin 3 → Token (Fin 2),
    jamRow (Fin 2) .buckled w ∈ buRows ↔
      tokens (jamRow (Fin 2) .buckled w) = ({.zero, .pos 0, .neg 0} : Multiset (jamSpec (Fin 2) .buckled).A) := fun w =>
  (mem_singleRows_iff_tokens _ _ _ (by decide +kernel) (by decide +kernel) _).trans or_self_iff

theorem bbuRows_tokens : ∀ w : Fin 3 → Token (Fin 2),
    jamRow (Fin 2) .buckled w ∈ bbuRows ↔
      (tokens (jamRow (Fin 2) .buckled w) = ({.zero, .pos 0, .neg 1} : Multiset (jamSpec (Fin 2) .buckled).A) ∨
       tokens (jamRow (Fin 2) .buckled w) = ({.zero, .neg 0, .pos 1} : Multiset (jamSpec (Fin 2) .buckled).A)) := fun w =>
  mem_singleRows_iff_tokens _ _ _ (by decide +kernel) (by decide +kernel) _

end ColumnarGSets.Instances.JAM
