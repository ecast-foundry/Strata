module

public import ColumnarGSets.KappaOptimal
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Valid: legacy PL validity predicate and the set `XPL n`

**Legacy status**: This module defines `ValidRowPL`, `ValidChainPL`, and
`XPL n`, the PL validity predicate and the set of valid PL chains. It is
partially superseded by `Instances/JAM/ValidRows.lean` (the 4 binary
options, with `XBPL`, `XBU`, `XBBU`). Kept because the legacy
`Burnside.lean` depends on it. Migration pending
([ADR-0012](../../docs/adr/0012-legacy-migration-pending.md)).

## Main definitions

- `AtomPL := Unit`: the PL alphabet (single atom `j`).
- `ValidRowPL r`: `r` is a permutation of `[+0, +j, +j]`.
- `validRowPL e`: the row with `+0` at position `e`.
- `ValidChainPL c`: all rows of `c` are `ValidRowPL`.
- `XPL n := { c : Chain .planar AtomPL n // ValidChainPL c }`: the set of
  valid PL chains of length `n`.

## Main results

- `ValidRowPL_iff`: `ValidRowPL r ↔ ∃ e, r = validRowPL e`.
- `ValidRowPL_smul_S3_iff`: `ValidRowPL` is `S₃`-invariant.
- `ValidChainPL_smul`, `ValidChainPL_flip`: `ValidChainPL` is `G`-invariant.
- `XPL_equiv`: a bijection `XPL n ≃ (Fin n → Fin 3)`.
- `card_XPL n = 3^n`: the cardinality of `XPL n`.

## Implementation notes

**The `XPL n` cardinality `3^n`** comes from the bijection with `Fin n →
Fin 3`: each row is determined by the position of the `+0` token, which
has 3 possibilities. The bijection `XPL_equiv` is explicit.

**The `G`-invariance** of `ValidChainPL` is what allows `G` to act on
`XPL n`, which is used in `Burnside.lean` (S_PL, the Burnside count for
PL). The invariance proof is `ValidChainPL_smul`.

**The `[DecidableEq]`** for `ValidChainPL` is derived from the underlying
`Finset` membership (via `Fintype.decidableForallFintype`), which is
needed for `Subtype.fintype` in `XPL`.

## References

- Paper §3, Table 1 (option 1, PL).
- Paper §3, `subsec:jam-columnar` (the PL instantiation).
- [ADR-0002](../../docs/adr/0002-planar-buckled-distinction.md): the
  planar/buckled distinction (PL is planar).
- [ADR-0012](../../docs/adr/0012-legacy-migration-pending.md): migration
  plan.
- Related: `Instances/JAM/ValidRows.lean` (the 4 binary options, including
  PL), `Burnside.lean` (S_PL).
-/

@[expose] public section

namespace ColumnarGSets

open Classical

variable {n : ℕ}

abbrev AtomPL := Unit

def ValidRowPL (r : Row AtomPL) : Prop :=
  ∃ e : Fin 3, r e = .zero ∧ ∀ i : Fin 3, i ≠ e → r i = .pos ()

def validRowPL (e : Fin 3) : Row AtomPL :=
  fun i => if i = e then .zero else .pos ()

lemma validRowPL_valid (e : Fin 3) : ValidRowPL (validRowPL e) :=
  ⟨e, by simp [validRowPL], fun i hi => by simp [validRowPL, hi]⟩

lemma ValidRowPL_iff (r : Row AtomPL) :
    ValidRowPL r ↔ ∃ e : Fin 3, r = validRowPL e := by
  constructor
  · rintro ⟨e, he, hrest⟩
    refine ⟨e, ?_⟩
    funext i
    by_cases hi : i = e
    · subst hi; simp [validRowPL, he]
    · simp [validRowPL, hi, hrest i hi]
  · rintro ⟨e, rfl⟩
    exact validRowPL_valid e

lemma validRowPL_injective : Function.Injective validRowPL := by
  intro e₁ e₂ h
  by_contra hne
  have h1 : validRowPL e₁ e₁ = .zero := by simp [validRowPL]
  have h2 : validRowPL e₂ e₁ = .pos () := by simp [validRowPL, hne]
  rw [h] at h1
  rw [h1] at h2
  cases h2

lemma validRowPL_smul_S3 (π : Equiv.Perm (Fin 3)) (e : Fin 3) :
    π • validRowPL e = validRowPL (π e) := by
  funext j
  change validRowPL e (π.symm j) = validRowPL (π e) j
  by_cases h : j = π e
  · rw [h, Equiv.symm_apply_apply]
    simp [validRowPL]
  · have h' : π.symm j ≠ e := by
      intro he
      apply h
      rw [← he]
      simp
    simp [validRowPL, h, h']

lemma ValidRowPL_smul_S3_iff (π : Equiv.Perm (Fin 3)) (r : Row AtomPL) :
    ValidRowPL (π • r) ↔ ValidRowPL r := by
  constructor
  · intro h
    rw [ValidRowPL_iff] at h ⊢
    obtain ⟨e, he⟩ := h
    refine ⟨π.symm e, ?_⟩
    have h1 : π.symm • (π • r) = π.symm • validRowPL e := by rw [he]
    have h2 : π.symm • (π • r) = r := by
      rw [smul_smul]
      have hinv : π.symm * π = 1 := by
        ext x
        simp
      rw [hinv, one_smul]
    rw [← h2, h1, validRowPL_smul_S3]
  · intro h
    rw [ValidRowPL_iff] at h ⊢
    obtain ⟨e, he⟩ := h
    refine ⟨π e, ?_⟩
    rw [he, validRowPL_smul_S3]

def ValidChainPL (c : Chain .planar AtomPL n) : Prop :=
  ∀ i : Fin n, ValidRowPL (c.rows i)

def XPL (n : ℕ) := { c : Chain .planar AtomPL n // ValidChainPL c }

noncomputable instance (n : ℕ) : Fintype (XPL n) := by
  unfold XPL
  exact Subtype.fintype _

noncomputable instance (n : ℕ) : DecidableEq (XPL n) :=
  Classical.decEq _

lemma ValidChainPL_smul_S3 (π : Equiv.Perm (Fin 3)) (c : Chain .planar AtomPL n) :
    ValidChainPL (π • c) ↔ ValidChainPL c := by
  unfold ValidChainPL
  constructor
  · intro h i
    have hi : ValidRowPL ((π • c).rows i) := h i
    have heq : (π • c).rows i = π • c.rows i := rfl
    rw [heq] at hi
    exact (ValidRowPL_smul_S3_iff π (c.rows i)).mp hi
  · intro h i
    have hi : ValidRowPL (c.rows i) := h i
    have heq : (π • c).rows i = π • c.rows i := rfl
    rw [heq]
    exact (ValidRowPL_smul_S3_iff π (c.rows i)).mpr hi

lemma ValidChainPL_flip (c : Chain .planar AtomPL n) :
    ValidChainPL c.flip ↔ ValidChainPL c := by
  unfold ValidChainPL
  have key : ∀ i, c.flip.rows i = c.rows (Fin.rev i) := fun i => rfl
  have key2 : ∀ i, c.rows i = c.flip.rows (Fin.rev i) := fun i => by
    rw [key]; simp
  constructor
  · intro h i; rw [key2]; exact h _
  · intro h i; rw [key]; exact h _

lemma ValidChainPL_smul (g : G) (c : Chain .planar AtomPL n) :
    ValidChainPL (g • c) ↔ ValidChainPL c := by
  obtain ⟨π, σ⟩ := g
  show ValidChainPL (π • Z2.action .planar σ c) ↔ _
  unfold Z2.action
  split_ifs with h
  · rw [ValidChainPL_smul_S3]
  · rw [ValidChainPL_smul_S3]
    show ValidChainPL c.flip ↔ ValidChainPL c
    exact ValidChainPL_flip c

noncomputable instance (n : ℕ) : MulAction G (XPL n) where
  smul g c := ⟨g • c.val, (ValidChainPL_smul g c.val).mpr c.property⟩
  one_smul c := by
    apply Subtype.ext
    show (1 : G) • c.val = c.val
    exact one_smul _ _
  mul_smul g h c := by
    apply Subtype.ext
    show (g * h) • c.val = g • (h • c.val)
    exact mul_smul _ _ _

noncomputable def zeroPos (r : Row AtomPL) (h : ValidRowPL r) : Fin 3 :=
  Classical.choose ((ValidRowPL_iff r).mp h)

lemma validRowPL_zeroPos (r : Row AtomPL) (h : ValidRowPL r) :
    validRowPL (zeroPos r h) = r :=
  (Classical.choose_spec ((ValidRowPL_iff r).mp h)).symm

noncomputable def XPL_equiv (n : ℕ) : XPL n ≃ (Fin n → Fin 3) where
  toFun c := fun i => zeroPos (c.val.rows i) (c.property i)
  invFun f := ⟨⟨fun i => validRowPL (f i)⟩, fun i => validRowPL_valid (f i)⟩
  left_inv := by
    intro ⟨c, hc⟩
    apply Subtype.ext
    apply Chain.ext
    funext i
    exact validRowPL_zeroPos (c.rows i) (hc i)
  right_inv := by
    intro f
    funext i
    exact validRowPL_injective (by rw [validRowPL_zeroPos])

lemma card_XPL (n : ℕ) : Fintype.card (XPL n) = 3 ^ n := by
  rw [Fintype.card_congr (XPL_equiv n)]
  simp

end ColumnarGSets
