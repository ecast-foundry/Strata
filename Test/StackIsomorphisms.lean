module

public import Test.StackOptions
public import Test.NecklacePrimitive
public import Strata.Framework.OrbitCount

/-!
# Test: isomorphisms between periodic options

For a period `k`, the options with layer group `D_k` are determined by how
the symmetries act on the two stacking choices, a homomorphism
`κ : D_k →* ℤ/2`. It is fixed by `κ(r)` and `κ(s)`, and `κ(r)` can swap
only when `k` is even (`κ(r)^k = 1`):

| option | `κ(r)` | `κ(s)` |
|---|---|---|
| `F` (non-polar) | `1` | `1` |
| `X` (Hägg type) | `1` | `v` |
| `Y` (alternating) | `v` | `1` |
| `Z` (alternating Hägg) | `v` | `v` |

For even `k`, swapping the choice at every odd position (a "gauge"
relabelling, well defined because the parity of a position is well defined
modulo an even `k`) turns `Y` into `F` and `Z` into `X`, compatibly with
`D_k`. So the four options are two `G`-sets: `F ≅ Y` and `X ≅ Z`, while
`F ≇ X` for every `k` (they have different numbers of orbits).

## Main definitions

- `altKappa m t`: `κ(r a) = a mod 2`, `κ(sr i) = i mod 2 + t` on `D_{2m+2}`;
  `t = 0` is `Y`, `t = 1` is `Z`.
- `baseKappa m t`: `κ(r a) = 0`, `κ(sr i) = t`; `t = 0` is `F`, `t = 1` is `X`.
- `gauge`: swap the choice at the odd positions.

## Main results

- **`gauge_smul`**: the gauge relabelling is equivariant from the
  alternating option to the base option.
- **`card_orbits_alt_eq_base`**: hence equal orbit counts (`Y` and `F`,
  `Z` and `X`).
- **`haggs_lt_flips`**: `X(k) < F(k)` for every `k`, so `F ≇ X`.
-/

@[expose] public section

namespace Strata.Test.Necklaces

open Strata Strata.Framework Function DihedralGroup MulAction

section Gauge

variable (m : ℕ)

/-- Parity of a position modulo an even period. -/
abbrev par : ZMod (2 * m + 1 + 1) →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ 2 * m + 1 + 1 from ⟨m + 1, by ring⟩) (ZMod 2)

lemma par_neg (x : ZMod (2 * m + 1 + 1)) : par m (-x) = par m x := by
  rw [map_neg, ZMod.neg_eq_self_mod_two]

/-- `κ` with `κ(r a) = a mod 2` and `κ(sr i) = i mod 2 + t`. -/
def altKappa (t : ZMod 2) : DihedralGroup (2 * m + 1 + 1) →* Multiplicative (ZMod 2) where
  toFun
    | r a => Multiplicative.ofAdd (par m a)
    | sr i => Multiplicative.ofAdd (par m i + t)
  map_one' := by
    rw [one_def]
    simp
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j
    · show Multiplicative.ofAdd (par m (i + j)) = _
      rw [map_add, ofAdd_add]
    · show Multiplicative.ofAdd (par m (j - i) + t) = _
      rw [map_sub]
      show _ = Multiplicative.ofAdd (par m i + (par m j + t))
      congr 1
      generalize par m i = a
      generalize par m j = b
      revert a b t
      decide
    · show Multiplicative.ofAdd (par m (i + j) + t) = _
      rw [map_add (par m)]
      show _ = Multiplicative.ofAdd (par m i + t + par m j)
      congr 1
      ring
    · show Multiplicative.ofAdd (par m (j - i)) = _
      rw [map_sub]
      show _ = Multiplicative.ofAdd (par m i + t + (par m j + t))
      congr 1
      generalize par m i = a
      generalize par m j = b
      revert a b t
      decide

/-- `κ` with `κ(r a) = 1` and `κ(sr i) = t`. -/
def baseKappa (t : ZMod 2) : DihedralGroup (2 * m + 1 + 1) →* Multiplicative (ZMod 2) where
  toFun
    | r _ => 1
    | sr _ => Multiplicative.ofAdd t
  map_one' := by rw [one_def]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j
    · rfl
    · show Multiplicative.ofAdd t = 1 * Multiplicative.ofAdd t
      rw [one_mul]
    · show Multiplicative.ofAdd t = Multiplicative.ofAdd t * 1
      rw [mul_one]
    · show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd t * Multiplicative.ofAdd t
      rw [← ofAdd_add]
      revert t
      decide

end Gauge

/-! ## Words of a stack spec -/

section Words

variable (n : ℕ) (H : Type) [Group H] (ρ : H →* DihedralGroup (n + 1))
  (κ : H →* Multiplicative (ZMod 2))

/-- The swap of the two choices, raised to `a ∈ ℤ/2`. -/
abbrev swapPow (a : Multiplicative (ZMod 2)) : Equiv.Perm Bool :=
  involutionHom (Equiv.swap false true) (Equiv.swap_mul_self false true) a

/-- The action on a stack, at a position: permute the positions, then swap the
choice according to `κ`. -/
lemma stack_smul_rows (g : (stackSpec n H ρ κ).P × (stackSpec n H ρ κ).K)
    (c : (stackSpec n H ρ κ).Chain (n + 1)) (x : Fin (n + 1)) (j : Fin (stackSpec n H ρ κ).r) :
    (g • c).rows x j = swapPow (κ g.2) (c.rows ((dihPerm (n + 1) (ρ g.2))⁻¹ x) j) := by
  show (stackSpec n H ρ κ).atomAct g.2 (c.rows (((stackSpec n H ρ κ).layerAct (n + 1) g.2)⁻¹ x)
    (((stackSpec n H ρ κ).colAct g.1)⁻¹ j)) = _
  have hl : ((stackSpec n H ρ κ).layerAct (n + 1) g.2)⁻¹ x = (dihPerm (n + 1) (ρ g.2))⁻¹ x := by
    rw [← stack_layerAct]
    rfl
  rw [hl, eq_site1 n H ρ κ (((stackSpec n H ρ κ).colAct g.1)⁻¹ j), eq_site1 n H ρ κ j]
  rfl

end Words

/-! ## The gauge relabelling -/

section GaugeMap

variable (m : ℕ) (t : ZMod 2)

/-- The alternating option (`Y` for `t = 0`, `Z` for `t = 1`). -/
abbrev altSpec : ColumnarSpec :=
  stackSpec (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) (altKappa m t)

/-- The base option (`F` for `t = 0`, `X` for `t = 1`). -/
abbrev baseSpec : ColumnarSpec :=
  stackSpec (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) (baseKappa m t)

lemma swapPow_swapPow (a b : Multiplicative (ZMod 2)) (x : Bool) :
    swapPow a (swapPow b x) = swapPow (a * b) x := by
  rw [swapPow, swapPow, swapPow, map_mul, Equiv.Perm.mul_apply]

/-- **Swap the choice at every odd position.** -/
def gaugeA (c : (altSpec m t).Chain (2 * m + 1 + 1)) : (baseSpec m t).Chain (2 * m + 1 + 1) :=
  ColumnarSpec.Chain.mk fun x j => swapPow (Multiplicative.ofAdd (par m x)) (c.rows x j)

/-- The inverse relabelling (the same swaps). -/
def gaugeB (c : (baseSpec m t).Chain (2 * m + 1 + 1)) : (altSpec m t).Chain (2 * m + 1 + 1) :=
  ColumnarSpec.Chain.mk fun x j => swapPow (Multiplicative.ofAdd (par m x)) (c.rows x j)

lemma swapPow_self (a : ZMod 2) (x : Bool) :
    swapPow (Multiplicative.ofAdd a) (swapPow (Multiplicative.ofAdd a) x) = x := by
  rw [swapPow_swapPow, ← ofAdd_add, show a + a = 0 by revert a; decide, ofAdd_zero, swapPow,
    map_one, Equiv.Perm.one_apply]

/-- The relabelling on the valid stacks (all stacks). -/
def gaugeEquiv :
    (stackRows (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) (altKappa m t)).chains
        (2 * m + 1 + 1) ≃
      (stackRows (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _)
        (baseKappa m t)).chains (2 * m + 1 + 1) where
  toFun c := ⟨gaugeA m t c.1, fun _ => trivial⟩
  invFun c := ⟨gaugeB m t c.1, fun _ => trivial⟩
  left_inv _ := Subtype.ext (ColumnarSpec.Chain.ext fun _ _ => swapPow_self _ _)
  right_inv _ := Subtype.ext (ColumnarSpec.Chain.ext fun _ _ => swapPow_self _ _)

/-- **The relabelling is equivariant**: `gauge (g • c) = g • gauge c`, for every
symmetry `g` of the period. -/
theorem gauge_smul (g : (altSpec m t).P × (altSpec m t).K)
    (c : (altSpec m t).Chain (2 * m + 1 + 1)) :
    gaugeA m t (g • c) = (@id ((baseSpec m t).P × (baseSpec m t).K) g) • gaugeA m t c := by
  refine ColumnarSpec.Chain.ext fun x j => ?_
  show swapPow _ ((g • c).rows x j) =
    ((@id ((baseSpec m t).P × (baseSpec m t).K) g) • gaugeA m t c).rows x j
  rw [stack_smul_rows (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) (altKappa m t)
    g c x j, stack_smul_rows]
  erw [swapPow_swapPow, swapPow_swapPow]
  congr 1
  refine congrArg swapPow ?_
  rcases g with ⟨p, h⟩
  rcases h with a | i
  · show Multiplicative.ofAdd (par m x) * Multiplicative.ofAdd (par m a) =
      1 * Multiplicative.ofAdd (par m ((dihPerm _ (r a))⁻¹ x))
    erw [dihPerm_inv_r]
    rw [one_mul, ← ofAdd_add]
    erw [map_sub]
    congr 1
    generalize par m x = u
    generalize par m a = w
    revert u w
    decide
  · show Multiplicative.ofAdd (par m x) * Multiplicative.ofAdd (par m i + t) =
      Multiplicative.ofAdd t * Multiplicative.ofAdd (par m ((dihPerm _ (sr i))⁻¹ x))
    erw [dihPerm_inv_sr]
    rw [← ofAdd_add, ← ofAdd_add]
    erw [map_sub, map_neg]
    congr 1
    have key : ∀ u w t : ZMod 2, u + (w + t) = t + (-u - w) := by decide
    exact key _ _ _

/-- **The alternating options have as many orbits as the base ones**:
`Y(k) = F(k)` and `Z(k) = X(k)` for even `k`. -/
theorem card_orbits_alt_eq_base :
    optCount (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) (altKappa m t) =
      optCount (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) (baseKappa m t) :=
  card_orbits_eq_of_surjective
    (MonoidHom.id (Equiv.Perm (Fin 1) × DihedralGroup (2 * m + 1 + 1)) :
      (altSpec m t).P × (altSpec m t).K →* (baseSpec m t).P × (baseSpec m t).K)
    (fun g => ⟨g, rfl⟩) (gaugeEquiv m t) fun g c => Subtype.ext (gauge_smul m t g c.1)

end GaugeMap

/-! ## The two classes -/

lemma baseKappa_zero (m : ℕ) : baseKappa m 0 = 1 := by
  ext h
  rcases h with a | i <;> rfl

lemma baseKappa_one (m : ℕ) : baseKappa m 1 = dihParity (2 * m + 1 + 1) := by
  ext h
  rcases h with a | i <;> rfl

/-- **Alternating stacks are non-polar stacks in disguise**: `Y(k) = F(k)` for
even `k`. -/
theorem alt_zero_eq_flips (m : ℕ) :
    optCount (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) (altKappa m 0) =
      flips (2 * m + 1) := by
  rw [card_orbits_alt_eq_base, baseKappa_zero]

/-- **Alternating Hägg stacks are Hägg stacks in disguise**: `Z(k) = X(k)` for
even `k`. -/
theorem alt_one_eq_haggs (m : ℕ) :
    optCount (2 * m + 1) (DihedralGroup (2 * m + 1 + 1)) (MonoidHom.id _) (altKappa m 1) =
      haggs (2 * m + 1) := by
  rw [card_orbits_alt_eq_base, baseKappa_one]

/-- **Fewer Hägg-type stacks than non-polar ones**, for every period: only the
reflections that fix no position fix Hägg-type stacks, and they fix fewer. -/
theorem haggs_lt_flips (n : ℕ) : haggs n < flips n := by
  have h1 := haggs_closed n
  have h2 := flips_closed n
  have hk : 0 < 2 * (n + 1) := by omega
  refine Nat.lt_of_mul_lt_mul_right (a := 2 * (n + 1)) ?_
  rw [h1, h2]
  apply Nat.add_lt_add_left
  split_ifs with he
  · have : 0 < (n + 1) / 2 := by obtain ⟨t, ht⟩ := he; omega
    have : 0 < 2 ^ ((n + 1) / 2 + 1) := by positivity
    nlinarith
  · positivity

/-- **Non-polar and Hägg-type stacks are never isomorphic `G`-sets**: an
equivariant bijection would give the same number of orbits. -/
theorem flips_not_equiv_haggs (n : ℕ) :
    ¬ ∃ E : (stackRows n (DihedralGroup (n + 1)) (MonoidHom.id _) 1).chains (n + 1) ≃
        (stackRows n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))).chains (n + 1),
      ∀ (g : (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) 1).P ×
          (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) 1).K) c,
        E (g • c) = (@id ((stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _)
          (dihParity (n + 1))).P × (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _)
          (dihParity (n + 1))).K) g) • E c := by
  rintro ⟨E, hE⟩
  have h := card_orbits_eq_of_surjective
    (G := (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) 1).P ×
      (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) 1).K)
    (H := (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))).P ×
      (stackSpec n (DihedralGroup (n + 1)) (MonoidHom.id _) (dihParity (n + 1))).K)
    (MonoidHom.id _) (fun g => ⟨g, rfl⟩) E hE
  have := haggs_lt_flips n
  rw [flips, haggs, optCount, optCount] at this
  omega

/-- info: 'Strata.Test.Necklaces.flips_not_equiv_haggs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flips_not_equiv_haggs

/-- info: 'Strata.Test.Necklaces.alt_one_eq_haggs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alt_one_eq_haggs

end Strata.Test.Necklaces
