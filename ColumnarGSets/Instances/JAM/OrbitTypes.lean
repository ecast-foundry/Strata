module

public import ColumnarGSets.Alphabets.OrbitTypes
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import ColumnarGSets.Instances.JAM.SubgroupClassification
public meta import ColumnarGSets.Instances.JAM.SubgroupClassification

/-!
# Orbit types of JAM chains: the USCI-CF exponents

Every orbit of a finite `G`-set has a **type**: the unique `Uᵢ` to which its
stabilizers are conjugate (`subgroup_classification`). With `aᵢ(X)` the
number of orbits of type `Uᵢ`, the marks satisfy the Burnside-ring identity

  `β_X(Uⱼ) = Σᵢ aᵢ(X) · M(G/Uᵢ, Uⱼ)`        (`marks_system`)

with `M` the table of marks of `MarksTable.lean`, which is triangular. With
the marks of `X_n` known for every `n` (`ChainMarks.lean`), the
multiplicities `aᵢ(n)` follow, and with them the paper's USCI-CF monomial

  `USCI-CF(X_n) = ∏ᵢ σᵢ^{aᵢ(n)}`,   `σᵢ ∈ {a_{dᵢ}, c_{dᵢ}}`, `dᵢ = 12 / |Uᵢ|`,

whose sphericities `σᵢ` are given by `sphericity` (`Chirality.lean`).

## The model of each orbit type

`G` acts on its own subsets by left translation; the subset `Uᵢ` has
stabilizer exactly `Uᵢ` (`stabilizer_model`), so its orbit is a copy of
`G/Uᵢ`. Its marks are computed and agree with the paper's table of marks
(`modelMark_eq`): this links `MarksTable.lean` (cosets as finite sets) with
marks of `G`-sets.

## Main results

- `marks_system`: the identity above, for any finite `G`-set.
- `orbitMult_of_tablePL`, `…BPL`, `…BU`, `…BBU`: the multiplicities for
  each of the four tables, for every `n ≥ 2`; `usci_*` for the eight options.

| option | nonzero exponents (types) |
|---|---|
| PL | `U₁, U₂, U₄`, and exactly one orbit of type `U₆` |
| BPL ≅ 5, BU ≅ 6, BBU ≅ 7 ≅ 8 | `U₁, U₂, U₄` |

All other types never occur. In particular `U₃, U₅, U₇` (chiral types
inside `G⁺` other than the trivial one) and `U₈, U₉, U₁₀` never occur.

## References

- Paper §5.1–5.2, `tab:marks`, `rem:usci-cf`, `rem:orbit-polynomial`,
  `app:bijection` (the five `n = 2` BPL orbits: one of type `U₂`, three of
  type `U₄`, one of type `U₁`).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets MulAction
open Pointwise

/-- The group `G = S₃ × ℤ/2` (as the group of the BBU spec). -/
abbrev GB : Type := Gs (Fin 2) .buckled

/-! ## The model orbits `G/Uᵢ` -/

theorem stab_model : ∀ i : Fin 10, ∀ g : GB, g • subgroupOfB i = subgroupOfB i ↔ g ∈ subgroupOfB i := by
  native_decide

/-- The subset `Uᵢ` of `G` has stabilizer `Uᵢ` under left translation. -/
lemma stabilizer_model (i : Fin 10) :
    stabilizer GB (subgroupOfB i) = Usub (Fin 2) .buckled i := by
  ext g
  rw [mem_stabilizer_iff]
  exact stab_model i g

/-- The mark of `Uⱼ` on the orbit of `Uᵢ`, by computation. -/
def modelMark (i j : Fin 10) : ℕ :=
  (((Finset.univ : Finset GB).image (· • subgroupOfB i)).filter
    fun C => ∀ h ∈ subgroupOfB j, h • C = C).card

lemma mark_model (i j : Fin 10) :
    mark (Usub (Fin 2) .buckled j) (orbitSub (G := GB) (subgroupOfB i)) = modelMark i j := by
  rw [modelMark, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun y => ⟨y.1.1, Finset.mem_filter.2 ⟨by
          obtain ⟨g, hg⟩ := y.1.2
          exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, hg⟩,
        fun h hh => congrArg Subtype.val (y.2 h hh)⟩⟩
      invFun := fun C => ⟨⟨C.1, by
          obtain ⟨g, -, hg⟩ := Finset.mem_image.1 (Finset.mem_filter.1 C.2).1
          exact ⟨g, hg⟩⟩,
        fun h hh => Subtype.ext ((Finset.mem_filter.1 C.2).2 h hh)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **The model marks are the paper's table of marks.** -/
theorem modelMark_eq : ∀ i j, modelMark i j = Burnside.expectedMarks i j := by native_decide

/-! ## Orbit types and multiplicities -/

variable (X : Type) [MulAction GB X] [Finite X]

/-- The type of an orbit: the representative its stabilizers are conjugate to. -/
noncomputable def orbitType (O : Quotient (orbitRel GB X)) : Fin 10 :=
  Classical.choose (subgroup_classification (stabilizer GB O.out))

omit [Finite X] in
lemma orbitType_spec (O : Quotient (orbitRel GB X)) :
    ∃ g : GB, stabilizer GB O.out =
      (Usub (Fin 2) .buckled (orbitType X O)).map (MulAut.conj g).toMonoidHom :=
  Classical.choose_spec (subgroup_classification (stabilizer GB O.out))

/-- **The multiplicity `aᵢ(X)`**: the number of orbits of type `Uᵢ`. -/
noncomputable def orbitMult (i : Fin 10) : ℕ :=
  Nat.card {O : Quotient (orbitRel GB X) // orbitType X O = i}

omit [Finite X] in
/-- The mark of `Uⱼ` on an orbit depends only on its type. -/
lemma mark_orbit (O : Quotient (orbitRel GB X)) (j : Fin 10) :
    mark (Usub (Fin 2) .buckled j) (orbitSub (G := GB) O.out) =
      Burnside.expectedMarks (orbitType X O) j := by
  obtain ⟨g, hg⟩ := orbitType_spec X O
  have hstab : stabilizer GB (g⁻¹ • O.out) = stabilizer GB (subgroupOfB (orbitType X O)) := by
    have hc : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id GB :=
      MonoidHom.ext fun h => by simp [mul_assoc]
    rw [stabilizer_smul_eq_stabilizer_map_conj, hg, Subgroup.map_map, hc, Subgroup.map_id,
      stabilizer_model]
  rw [← orbitSub_smul g⁻¹ O.out, mark_orbitSub_of_stabilizer_eq hstab, mark_model, modelMark_eq]

/-- **The Burnside-ring identity**: `β_X(Uⱼ) = Σᵢ aᵢ(X) · M(G/Uᵢ, Uⱼ)`. -/
theorem marks_system (j : Fin 10) :
    mark (Usub (Fin 2) .buckled j) X = ∑ i, orbitMult X i * Burnside.expectedMarks i j := by
  classical
  let _ := Fintype.ofFinite (Quotient (orbitRel GB X))
  rw [mark_eq_sum_orbits]
  rw [Finset.sum_congr rfl fun O _ => mark_orbit X O j]
  rw [← Finset.sum_fiberwise Finset.univ (orbitType X)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun O hO => by rw [(Finset.mem_filter.1 hO).2], Finset.sum_const,
    smul_eq_mul, orbitMult, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma sum10 (f : Fin 10 → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]; ring

/-- The ten equations of the identity, written out (`aᵢ` = `orbitMult X i`,
indices from 0: `i` stands for `U_{i+1}`). The table is triangular. -/
theorem marks_equations :
    let a := orbitMult X
    let β := fun j => mark (Usub (Fin 2) .buckled j) X
    β 0 = 12 * a 0 + 6 * a 1 + 6 * a 2 + 6 * a 3 + 4 * a 4 + 3 * a 5 + 2 * a 6 + 2 * a 7 +
        2 * a 8 + a 9 ∧
    β 1 = 6 * a 1 + 3 * a 5 + 2 * a 8 + a 9 ∧
    β 2 = 2 * a 2 + a 5 + 2 * a 6 + a 9 ∧
    β 3 = 2 * a 3 + a 5 + 2 * a 7 + a 9 ∧
    β 4 = 4 * a 4 + 2 * a 6 + 2 * a 7 + 2 * a 8 + a 9 ∧
    β 5 = a 5 + a 9 ∧ β 6 = 2 * a 6 + a 9 ∧ β 7 = 2 * a 7 + a 9 ∧ β 8 = 2 * a 8 + a 9 ∧
    β 9 = a 9 := by
  intro a β
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [β, a, marks_system, sum10] <;> simp [Burnside.expectedMarks] <;> ring

/-! ## The four tables -/

section Tables

variable {X} (n : ℕ) (hn : 2 ≤ n)
include hn

lemma zero_pow_n : (0 : ℕ) ^ n = 0 := zero_pow (by omega)
lemma zero_pow_half : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)

/-- **Orbit types for the PL table**: one orbit of type `U₆`, and orbits of
types `U₁, U₂, U₄` only otherwise. -/
theorem orbitMult_of_tablePL
    (h : ∀ j, mark (Usub (Fin 2) .buckled j) X = chainMark (tablePL j) n) :
    let a := orbitMult X
    a 2 = 0 ∧ a 4 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧ a 5 = 1 ∧
    2 * a 3 + 1 = 3 ^ (n / 2) ∧ 6 * a 1 + 3 = 3 ^ (n / 2) * 3 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 + 3 = 3 ^ n := by
  intro a
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := marks_equations X
  simp only [h, chainMark, tablePL] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp [zero_pow_n n hn, zero_pow_half n hn] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Orbit types for the BPL table** (BPL, option 5). -/
theorem orbitMult_of_tableBPL
    (h : ∀ j, mark (Usub (Fin 2) .buckled j) X = chainMark (tableBPL j) n) :
    let a := orbitMult X
    a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    2 * a 3 = 6 ^ (n / 2) * 0 ^ (n % 2) ∧ 6 * a 1 = 6 ^ (n / 2) * 6 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 = 6 ^ n := by
  intro a
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := marks_equations X
  simp only [h, chainMark, tableBPL] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp [zero_pow_n n hn, zero_pow_half n hn] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Orbit types for the BU table** (BU, option 6). -/
theorem orbitMult_of_tableBU
    (h : ∀ j, mark (Usub (Fin 2) .buckled j) X = chainMark (tableBU j) n) :
    let a := orbitMult X
    a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    2 * a 3 = 6 ^ (n / 2) * 2 ^ (n % 2) ∧ 6 * a 1 = 6 ^ (n / 2) * 0 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 = 6 ^ n := by
  intro a
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := marks_equations X
  simp only [h, chainMark, tableBU] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp [zero_pow_n n hn, zero_pow_half n hn] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Orbit types for the BBU table** (BBU, options 7, 8). -/
theorem orbitMult_of_tableBBU
    (h : ∀ j, mark (Usub (Fin 2) .buckled j) X = chainMark (tableBBU j) n) :
    let a := orbitMult X
    a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    2 * a 3 = 12 ^ (n / 2) * 0 ^ (n % 2) ∧ 6 * a 1 = 12 ^ (n / 2) * 0 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 = 12 ^ n := by
  intro a
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := marks_equations X
  simp only [h, chainMark, tableBBU] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp [zero_pow_n n hn, zero_pow_half n hn] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Tables

/-! ## The eight options -/

/-! The chains of the planar options and of the three-species options are
`G`-sets over the same group `S₃ × ℤ/2`, written here as `GB`. -/

instance (n : ℕ) : MulAction GB (plRows.chains n) :=
  inferInstanceAs (MulAction (Gs Unit .planar) _)
instance (n : ℕ) : MulAction GB (bplRows.chains n) :=
  inferInstanceAs (MulAction (Gs (Fin 2) .planar) _)
instance (n : ℕ) : MulAction GB (opt5Rows.chains n) :=
  inferInstanceAs (MulAction (Gs (Fin 2) .planar) _)
instance (n : ℕ) : MulAction GB (opt8Rows.chains n) :=
  inferInstanceAs (MulAction (Gs (Fin 3) .buckled) _)

/-- **USCI-CF exponents of PL**, for every `n ≥ 2` (`aᵢ` = number of orbits of
type `U_{i+1}`). -/
theorem usci_PL (n : ℕ) (hn : 2 ≤ n) :
    let a := orbitMult (plRows.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧ a 5 = 1 ∧
    2 * a 3 + 1 = 3 ^ (n / 2) ∧ 6 * a 1 + 3 = 3 ^ (n / 2) * 3 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 + 3 = 3 ^ n :=
  orbitMult_of_tablePL n hn fun j => marks_PL j n

/-- **USCI-CF exponents of BPL**, for every `n ≥ 2` (`aᵢ` = number of orbits of
type `U_{i+1}`). -/
theorem usci_BPL (n : ℕ) (hn : 2 ≤ n) :
    let a := orbitMult (bplRows.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    2 * a 3 = 6 ^ (n / 2) * 0 ^ (n % 2) ∧ 6 * a 1 = 6 ^ (n / 2) * 6 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 = 6 ^ n :=
  orbitMult_of_tableBPL n hn fun j => marks_BPL j n

/-- **USCI-CF exponents of BU**, for every `n ≥ 2` (`aᵢ` = number of orbits of
type `U_{i+1}`). -/
theorem usci_BU (n : ℕ) (hn : 2 ≤ n) :
    let a := orbitMult (buRows.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    2 * a 3 = 6 ^ (n / 2) * 2 ^ (n % 2) ∧ 6 * a 1 = 6 ^ (n / 2) * 0 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 = 6 ^ n :=
  orbitMult_of_tableBU n hn fun j => marks_BU j n

/-- **USCI-CF exponents of BBU**, for every `n ≥ 2` (`aᵢ` = number of orbits of
type `U_{i+1}`). -/
theorem usci_BBU (n : ℕ) (hn : 2 ≤ n) :
    let a := orbitMult (bbuRows.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    2 * a 3 = 12 ^ (n / 2) * 0 ^ (n % 2) ∧ 6 * a 1 = 12 ^ (n / 2) * 0 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 = 12 ^ n :=
  orbitMult_of_tableBBU n hn fun j => marks_BBU j n

/-- **USCI-CF exponents of opt5**, for every `n ≥ 2` (`aᵢ` = number of orbits of
type `U_{i+1}`). -/
theorem usci_opt5 (n : ℕ) (hn : 2 ≤ n) :
    let a := orbitMult (opt5Rows.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    2 * a 3 = 6 ^ (n / 2) * 0 ^ (n % 2) ∧ 6 * a 1 = 6 ^ (n / 2) * 6 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 = 6 ^ n :=
  orbitMult_of_tableBPL n hn fun j => marks_opt5 j n

/-- **USCI-CF exponents of opt6**, for every `n ≥ 2` (`aᵢ` = number of orbits of
type `U_{i+1}`). -/
theorem usci_opt6 (n : ℕ) (hn : 2 ≤ n) :
    let a := orbitMult (opt6Rows.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    2 * a 3 = 6 ^ (n / 2) * 2 ^ (n % 2) ∧ 6 * a 1 = 6 ^ (n / 2) * 0 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 = 6 ^ n :=
  orbitMult_of_tableBU n hn fun j => marks_opt6 j n

/-- **USCI-CF exponents of opt7**, for every `n ≥ 2` (`aᵢ` = number of orbits of
type `U_{i+1}`). -/
theorem usci_opt7 (n : ℕ) (hn : 2 ≤ n) :
    let a := orbitMult (opt7Rows.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    2 * a 3 = 12 ^ (n / 2) * 0 ^ (n % 2) ∧ 6 * a 1 = 12 ^ (n / 2) * 0 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 = 12 ^ n :=
  orbitMult_of_tableBBU n hn fun j => marks_opt7 j n

/-- **USCI-CF exponents of opt8**, for every `n ≥ 2` (`aᵢ` = number of orbits of
type `U_{i+1}`). -/
theorem usci_opt8 (n : ℕ) (hn : 2 ≤ n) :
    let a := orbitMult (opt8Rows.chains n)
    a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    2 * a 3 = 12 ^ (n / 2) * 0 ^ (n % 2) ∧ 6 * a 1 = 12 ^ (n / 2) * 0 ^ (n % 2) ∧
    12 * a 0 + 6 * a 1 + 6 * a 3 = 12 ^ n :=
  orbitMult_of_tableBBU n hn fun j => marks_opt8 j n

end ColumnarGSets.Instances.JAM
