module

public import Strata.Framework.PeriodicWalks
public import Strata.Framework.Involution
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Int.GCD

/-!
# Periodic stacks with constraints between adjacent layers

A **periodic stack** of period `k` (a polytype) is a map `c : ℤ/k → Y`
into a `G`-set of rows. The group acts on the positions through
`ρ : G →* D_k` (rotations shift the period, reflections turn it over) and
on the rows (`PeriodicChain Y ρ`). A relation `A` between rows is imposed on
every pair of adjacent positions, the last and the first included
(`chainsP`).

Fixed points (ADR-0019, phase 2), through the sequences `ℤ → Y`
(`PeriodicWalks.lean`):

- a rotation by `s` combined with `g` fixes a stack iff the stack takes
  values in the rows fixed by `g^q` and `c (i + D) = g^t • c i`, where
  `D = gcd(s, k)`, `q = k / D` and `t s ≡ D (mod k)`: a twisted block of
  `D` layers (`card_fixed_rot`);
- a reflection is moved to one of two axes and cut open into a stack that
  intertwines the reversal (`fixedReflEquiv`, then `card_refl_vertex_vertex`,
  `card_refl_vertex_edge`, `card_refl_edge_edge` in `PeriodicWalks.lean`).

When adjacent rows must differ (`A = (· ≠ ·)`), both counts close, in the
numbers `f = |Fix g|`, `m = |Fix g^q|`, `b = |Fix g²|`:

- rotation: `(m − 1)^D + (−1)^D (f − 1)` (`card_fixed_rot_ne`);
- reflection (`reflNe`, `card_fixed_refl_ne`), `k = 2L + 1`:
  `f (b − f) W_L`; `k = 2L` through two layers: `f² W_L + (−1)^L f`;
  through two gaps: `(b − f)² W_{L−1} + (−1)^{L−1} (b − f)`, with
  `b W_L = (b − 1)^L − (−1)^L` (`gW`);

and Burnside follows (`burnside_periodic_ne`).

## References

- [ADR-0019](../../docs/adr/0019-adjacency-constraints-transfer-matrices.md).
-/

@[expose] public section

namespace Strata.Framework

open Function DihedralGroup

/-! ## The dihedral group on the positions of a period -/

/-- `D_k` acting on `ℤ/k`: `r i` rotates by `i`, `sr i` reflects. -/
def dihPerm (k : ℕ) : DihedralGroup k → Equiv.Perm (ZMod k)
  | r i => Equiv.addRight i
  | sr i => ⟨fun x => -x - i, fun x => -x - i, fun x => by ring, fun x => by ring⟩

/-- The rotations of `D_k`: `ℤ/k` for polar layers, which cannot be
turned over. -/
def dihRot (k : ℕ) : Multiplicative (ZMod k) →* DihedralGroup k where
  toFun a := r (Multiplicative.toAdd a)
  map_one' := one_def.symm
  map_mul' _ _ := (r_mul_r _ _).symm

/-- **`D_k` acting on the `k` positions of a period.** -/
def dihAct (k : ℕ) : DihedralGroup k →* Equiv.Perm (ZMod k) where
  toFun := dihPerm k
  map_one' := by
    rw [one_def]
    ext x
    simp [dihPerm]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;> ext x <;>
      simp [dihPerm, Equiv.Perm.mul_apply, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;> ring

/-- Whether an element of `D_k` turns the period over. -/
def dihSign (k : ℕ) : DihedralGroup k →* Multiplicative (ZMod 2) where
  toFun
    | r _ => 1
    | sr _ => Z2.v
  map_one' := by rw [one_def]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;>
      simp [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
    decide

/-! ## Periodic stacks -/

variable {G : Type*} [Group G] (Y : Type*) [MulAction G Y] {k : ℕ} (ρ : G →* DihedralGroup k)

/-- **Periodic chains** of period `k`: maps from the positions `ℤ/k` to the
rows. `G` moves the positions through `ρ` and acts on the rows. -/
@[nolint unusedArguments]
def PeriodicChain (_ρ : G →* DihedralGroup k) : Type _ := ZMod k → Y

instance : MulAction G (PeriodicChain Y ρ) where
  smul g c := fun i => g • (c : ZMod k → Y) ((dihAct k (ρ g))⁻¹ i)
  one_smul c := by
    funext i
    show (1 : G) • (c : ZMod k → Y) ((dihAct k (ρ 1))⁻¹ i) = c i
    simp
  mul_smul g h c := by
    funext i
    show (g * h) • (c : ZMod k → Y) ((dihAct k (ρ (g * h)))⁻¹ i) =
      g • h • (c : ZMod k → Y) ((dihAct k (ρ h))⁻¹ ((dihAct k (ρ g))⁻¹ i))
    simp [map_mul, mul_inv_rev, Equiv.Perm.mul_apply, mul_smul]

variable {Y}

lemma periodic_smul_apply (g : G) (c : PeriodicChain Y ρ) (i : ZMod k) :
    (g • c : PeriodicChain Y ρ) i = g • (c : ZMod k → Y) ((dihAct k (ρ g))⁻¹ i) := rfl

variable (A : Y → Y → Prop)

/-- `A` is compatible with the group: an element that keeps the
orientation of the period keeps `A`, one that turns it over reverses it. -/
def IsAdjInvariantP : Prop :=
  ∀ g x y, A x y → if dihSign k (ρ g) = 1 then A (g • x) (g • y) else A (g • y) (g • x)

/-- **Constrained periodic stacks**: every pair of adjacent positions, the
last and the first included, satisfies `A`. -/
def chainsP (hA : IsAdjInvariantP ρ A) : SubMulAction G (PeriodicChain Y ρ) where
  carrier := {c | ∀ i, A ((c : ZMod k → Y) i) ((c : ZMod k → Y) (i + 1))}
  smul_mem' g c hc i := by
    rw [periodic_smul_apply, periodic_smul_apply]
    have h := hA g
    rcases hg : ρ g with s | s
    · simp only [hg, dihSign, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte] at h
      apply h
      have := hc ((dihAct k (r s))⁻¹ i)
      convert this using 2
      simp [dihAct, dihPerm, Equiv.Perm.inv_def]
      ring
    · have hv : (Z2.v : Multiplicative (ZMod 2)) ≠ 1 := by decide
      simp only [hg, dihSign, MonoidHom.coe_mk, OneHom.coe_mk, hv, ↓reduceIte] at h
      apply h
      have := hc ((dihAct k (sr s))⁻¹ (i + 1))
      convert this using 2
      simp [dihAct, dihPerm, Equiv.Perm.inv_def]
      ring

variable {ρ}

/-- **Burnside's lemma for constrained periodic stacks.** -/
theorem burnside_periodic [Fintype G] [Finite Y] [NeZero k] (hA : IsAdjInvariantP ρ A) :
    Nat.card (Quotient (MulAction.orbitRel G (chainsP ρ A hA))) * Nat.card G =
      ∑ g : G, Nat.card {c : PeriodicChain Y ρ // c ∈ chainsP ρ A hA ∧ g • c = c} := by
  classical
  let _ : Fintype Y := Fintype.ofFinite _
  let _ : Fintype (PeriodicChain Y ρ) := inferInstanceAs (Fintype (ZMod k → Y))
  let _ : Fintype (chainsP ρ A hA) := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel G (chainsP ρ A hA))) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      invFun := fun c => ⟨⟨c.1, c.2.1⟩, Subtype.ext c.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ## From `ℤ/k` to `ℤ` -/

section Transport

variable [NeZero k]

/-- A map on `ℤ/k` is a `k`-periodic sequence. -/
def zEquiv : (ZMod k → Y) ≃ {e : ℤ → Y // ∀ n, e (n + k) = e n} where
  toFun c := ⟨fun n => c n, fun n => by simp⟩
  invFun e := fun i => e.1 (i.val : ℤ)
  left_inv c := by
    funext i
    simp
  right_inv e := by
    apply Subtype.ext
    funext n
    simp only [ZMod.val_intCast]
    have := periodic_mul k e.1 e.2 (n / k) (n % k)
    rw [Int.emod_add_mul_ediv] at this
    exact this.symm

lemma forall_zmod {P : ZMod k → Prop} : (∀ i, P i) ↔ ∀ n : ℤ, P n :=
  ⟨fun h n => h n, fun h i => by simpa using h (i.val : ℤ)⟩

lemma mem_chainsP_iff (hA : IsAdjInvariantP ρ A) (c : PeriodicChain Y ρ) :
    c ∈ chainsP ρ A hA ↔ ZChained A (fun n : ℤ => (c : ZMod k → Y) n) := by
  show (∀ i, _) ↔ _
  rw [forall_zmod]
  refine forall_congr' fun n => ?_
  push_cast
  rfl

lemma fixed_rot_iff (g : G) (s : ZMod k) (hg : ρ g = r s) (c : PeriodicChain Y ρ) :
    g • c = c ↔ ∀ n : ℤ, (c : ZMod k → Y) ((n + s.val : ℤ)) = g • (c : ZMod k → Y) n := by
  have hinv : ∀ i, (dihAct k (ρ g))⁻¹ i = i - s := fun i => by
    rw [hg, Equiv.Perm.inv_def]
    simp [dihAct, dihPerm, sub_eq_add_neg]
  constructor
  · intro h n
    have := congrFun h ((n : ZMod k) + s)
    rw [periodic_smul_apply, hinv, add_sub_cancel_right] at this
    push_cast
    simpa using this.symm
  · intro h
    funext i
    rw [periodic_smul_apply, hinv]
    have := h ((i - s).val : ℤ)
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, sub_add_cancel] at this
    exact this.symm

/-- **Fixed constrained stacks of a rotation** by `s`, as periodic
sequences: `e (n + s) = g • e n`. -/
def fixedRotEquiv (hA : IsAdjInvariantP ρ A) (g : G) (s : ZMod k) (hg : ρ g = r s) :
    {c : PeriodicChain Y ρ // c ∈ chainsP ρ A hA ∧ g • c = c} ≃
      {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (n + s.val) = g • e n) ∧ ZChained A e} :=
  (Equiv.subtypeEquiv (p := fun c : PeriodicChain Y ρ => c ∈ chainsP ρ A hA ∧ g • c = c)
      (q := fun e : {e : ℤ → Y // ∀ n, e (n + k) = e n} =>
        (∀ n, e.1 (n + s.val) = g • e.1 n) ∧ ZChained A e.1)
      (zEquiv (Y := Y) (k := k) : PeriodicChain Y ρ ≃ _) fun c => by
    rw [mem_chainsP_iff, fixed_rot_iff g s hg, and_comm]
    rfl).trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun e : ℤ → Y => ∀ n, e (n + k) = e n)
      (fun e => (∀ n, e (n + s.val) = g • e n) ∧ ZChained A e))

end Transport

/-! ## Rotations: twisted blocks -/

section Rotation

variable (g : G)

/-- The rows fixed by `g ^ a`. -/
abbrev FixPow (Y : Type*) [MulAction G Y] (g : G) (a : ℕ) : Type _ := {y : Y // g ^ a • y = y}

lemma pow_fixed {y : Y} (hy : g • y = y) (n : ℕ) : g ^ n • y = y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, hy, ih]

lemma zpow_fixed {y : Y} (hy : g • y = y) (m : ℤ) : g ^ m • y = y := by
  have hi : g⁻¹ • y = y := by rw [inv_smul_eq_iff, hy]
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, mul_smul, hy, ih]
  | pred i ih => rw [zpow_sub_one, mul_smul, hi, ih]

/-- `g ^ t` on the rows fixed by `g ^ a`. -/
def twistPerm (Y : Type*) [MulAction G Y] (g : G) (a t : ℕ) : Equiv.Perm (FixPow Y g a) where
  toFun y := ⟨g ^ t • y.1, by rw [← mul_smul, (Commute.pow_pow_self g a t).eq, mul_smul, y.2]⟩
  invFun y := ⟨(g ^ t)⁻¹ • y.1, by
    rw [← mul_smul, (Commute.pow_pow_self g a t).inv_right.eq, mul_smul, y.2]⟩
  left_inv y := Subtype.ext (inv_smul_smul _ _)
  right_inv y := Subtype.ext (smul_inv_smul _ _)

lemma twistPerm_zpow (a t : ℕ) (Q : ℤ) :
    ∀ y : FixPow Y g a, ((twistPerm Y g a t ^ Q) y).1 = (g ^ t) ^ Q • y.1 := by
  induction Q using Int.induction_on with
  | zero => simp
  | succ i ih =>
    intro y
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one, mul_smul]
    rfl
  | pred i ih =>
    intro y
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one, mul_smul]
    rfl

lemma iter_rot (s : ℤ) (e : ℤ → Y) (h : ∀ n, e (n + s) = g • e n) (N : ℕ) (n : ℤ) :
    e (n + N * s) = g ^ N • e n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show n + ((N + 1 : ℕ) : ℤ) * s = n + N * s + s by push_cast; ring, h, ih, pow_succ',
      mul_smul]

variable {D a b t : ℕ} {m : ℤ}

/-- **Rotations reduce to twisted blocks**: with `k = D a`, `s = D b` and
`t b = 1 + a m`, a periodic chained sequence with `e (n + s) = g • e n`
takes values in the rows fixed by `g ^ a` and satisfies
`e (n + D) = g ^ t • e n`. -/
def rotReduce {s : ℕ} (hk : k = D * a) (hs : s = D * b) (htm : (t * b : ℤ) = 1 + a * m) :
    {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (n + s) = g • e n) ∧ ZChained A e} ≃
      {e : ℤ → FixPow Y g a // (∀ n, e (n + D) = twistPerm Y g a t (e n)) ∧
        ZChained (fun x y : FixPow Y g a => A x.1 y.1) e} where
  toFun e := ⟨fun n => ⟨e.1 n, calc
      g ^ a • e.1 n = e.1 (n + a * s) := (iter_rot g s e.1 e.2.2.1 a n).symm
      _ = e.1 (n + k * b) := congrArg e.1 (by subst hk hs; push_cast; ring)
      _ = e.1 n := periodic_mul k e.1 e.2.1 b n⟩, fun n => by
      apply Subtype.ext
      show e.1 (n + D) = g ^ t • e.1 n
      calc e.1 (n + D) = e.1 (n + D + k * m) := (periodic_mul k e.1 e.2.1 m (n + D)).symm
        _ = e.1 (n + t * s) := congrArg e.1 (by
            subst hk hs; push_cast; linear_combination -(D : ℤ) * htm)
        _ = g ^ t • e.1 n := iter_rot g s e.1 e.2.2.1 t n, fun n => e.2.2.2 n⟩
  invFun e := ⟨fun n => (e.1 n).1, fun n => by
      have h := congrArg Subtype.val (twisted_mul (twistPerm Y g a t) D e.1 e.2.1 a n)
      rw [twistPerm_zpow] at h
      show (e.1 (n + k)).1 = (e.1 n).1
      rw [show (n + k : ℤ) = n + D * a by rw [hk]; push_cast; ring, h]
      have hp : (g ^ t) ^ (a : ℤ) = (g ^ a) ^ (t : ℤ) := by
        rw [zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, mul_comm]
      rw [hp]
      exact zpow_fixed (g ^ a) (e.1 n).2 t, fun n => by
      have h := congrArg Subtype.val (twisted_mul (twistPerm Y g a t) D e.1 e.2.1 b n)
      rw [twistPerm_zpow] at h
      show (e.1 (n + s)).1 = g • (e.1 n).1
      rw [show (n + s : ℤ) = n + D * b by rw [hs]; push_cast; ring, h]
      have hp : (g ^ t) ^ (b : ℤ) = g * (g ^ a) ^ m := by
        rw [zpow_natCast, ← pow_mul, ← zpow_natCast,
          show ((t * b : ℕ) : ℤ) = 1 + a * m by push_cast; exact htm, zpow_add, zpow_one,
          zpow_mul, zpow_natCast]
      rw [hp, mul_smul, zpow_fixed (g ^ a) (e.1 n).2 m], fun n => e.2.2 n⟩
  left_inv e := rfl
  right_inv e := rfl

/-- **Bezout data of a rotation** by `s`: with `D = gcd(s, k)`, some `t`
and `m` satisfy `t (s / D) = 1 + (k / D) m`. -/
lemma rot_data (hk : 0 < k) (s : ℕ) :
    ∃ t : ℕ, ∃ m : ℤ, ((t : ℤ) * ((s / Nat.gcd s k : ℕ) : ℤ)) =
      1 + ((k / Nat.gcd s k : ℕ) : ℤ) * m := by
  have hD : 0 < Nat.gcd s k := Nat.gcd_pos_of_pos_right s hk
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left s k
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_right s k
  have hbez := Nat.gcd_eq_gcd_ab s k
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at ha; omega
    · exact h
  have hsD : s / Nat.gcd s k = b :=
    Nat.div_eq_of_eq_mul_left hD (by rw [mul_comm]; exact hb)
  have hkD : k / Nat.gcd s k = a :=
    Nat.div_eq_of_eq_mul_left hD (by rw [mul_comm]; exact ha)
  rw [hsD, hkD]
  have h1 : (b : ℤ) * Nat.gcdA s k + a * Nat.gcdB s k = 1 := by
    have hD' : (Nat.gcd s k : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
    apply mul_left_cancel₀ hD'
    have hs' : (s : ℤ) = Nat.gcd s k * b := by exact_mod_cast hb
    have hk' : (k : ℤ) = Nat.gcd s k * a := by exact_mod_cast ha
    rw [hs', hk'] at hbez
    linear_combination -hbez
  refine ⟨(Nat.gcdA s k % a).toNat, -(Nat.gcdB s k) - (Nat.gcdA s k / a) * b, ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast ha0.ne')), Int.emod_def]
  linear_combination h1

lemma sign_rot (h : G) (s : ZMod k) (hh : ρ h = r s) (n : ℕ) : dihSign k (ρ (h ^ n)) = 1 := by
  rw [map_pow, map_pow, hh]
  show (1 : Multiplicative (ZMod 2)) ^ n = 1
  exact one_pow n

lemma adj_iff_of_sign (hA : IsAdjInvariantP ρ A) (h : G) (hh : dihSign k (ρ h) = 1) (x y : Y) :
    A x y ↔ A (h • x) (h • y) := by
  constructor
  · intro hxy
    have := hA h x y hxy
    simpa only [hh, ↓reduceIte] using this
  · intro hxy
    have hi : dihSign k (ρ h⁻¹) = 1 := by rw [map_inv, map_inv, hh, inv_one]
    have := hA h⁻¹ _ _ hxy
    simpa only [hi, ↓reduceIte, inv_smul_smul] using this

/-- The twist closes the period: `(g ^ t) ^ b = g (g ^ a) ^ m`. -/
lemma twist_zpow_eq (htm : (t * b : ℤ) = 1 + a * m) : (g ^ t) ^ (b : ℤ) = g * (g ^ a) ^ m := by
  rw [zpow_natCast, ← pow_mul, ← zpow_natCast,
    show ((t * b : ℕ) : ℤ) = 1 + a * m by push_cast; exact htm, zpow_add, zpow_one,
    zpow_mul, zpow_natCast]

/-- The rows fixed by the twist `g ^ t` among those fixed by `g ^ a` are
the rows fixed by `g`. -/
def fixTwistEquiv (htm : (t * b : ℤ) = 1 + a * m) :
    {x : FixPow Y g a // twistPerm Y g a t x = x} ≃ {y : Y // g • y = y} where
  toFun x := ⟨x.1.1, by
    have ht : g ^ t • x.1.1 = x.1.1 := congrArg Subtype.val x.2
    have hm : (g ^ a) ^ m • x.1.1 = x.1.1 := zpow_fixed (g ^ a) x.1.2 m
    have hb := zpow_fixed (g ^ t) ht b
    rw [twist_zpow_eq g htm, mul_smul, hm] at hb
    exact hb⟩
  invFun y := ⟨⟨y.1, pow_fixed g y.2 a⟩, Subtype.ext (pow_fixed g y.2 t)⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- **Fixed stacks of a rotation**: walks of length `D - 1` in the rows
fixed by `g ^ a` that close up through `g ^ t`. -/
theorem card_fixed_rot [NeZero k] [Fintype Y] (hA : IsAdjInvariantP ρ A) (s : ZMod k)
    (hg : ρ g = r s) (hD : 0 < D) (hk : k = D * a) (hs : s.val = D * b)
    (htm : (t * b : ℤ) = 1 + a * m) :
    Nat.card {c : PeriodicChain Y ρ // c ∈ chainsP ρ A hA ∧ g • c = c} =
      ∑ x : FixPow Y g a, walksTo (fun x y : FixPow Y g a => A x.1 y.1)
        (fun y => A y.1 (twistPerm Y g a t x).1) (D - 1) x := by
  obtain ⟨L, rfl⟩ : ∃ L, D = L + 1 := ⟨D - 1, by omega⟩
  have hτ : ∀ x y : FixPow Y g a, A x.1 y.1 ↔
      A (twistPerm Y g a t x).1 (twistPerm Y g a t y).1 := fun x y =>
    adj_iff_of_sign A hA (g ^ t) (sign_rot g s hg t) x.1 y.1
  rw [Nat.card_congr ((fixedRotEquiv A hA g s hg).trans ((rotReduce (ρ := ρ) A g hk hs htm).trans
    (twistedEquiv _ (twistPerm Y g a t) (L + 1) hD hτ))), Nat.card_eq_fintype_card]
  have := card_chained_ends (fun x y : FixPow Y g a => A x.1 y.1) L (fun _ => True)
    (fun x y => A y.1 (twistPerm Y g a t x).1)
  simp only [↓reduceIte] at this
  refine (Fintype.card_congr (Equiv.subtypeEquivRight fun d => ?_)).trans this
  have e1 : (⟨L + 1 - 1, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp)
  have e0 : (⟨0, hD⟩ : Fin (L + 1)) = 0 := rfl
  rw [e1, e0, true_and]

/-- **Fixed stacks of a rotation when adjacent rows differ**: with
`D = gcd(s, k)`, `|Fix(g)| = (m - 1)^D + (-1)^D (f - 1)`, `m` the rows
fixed by `g ^ (k / D)`, `f` those fixed by `g`. -/
theorem card_fixed_rot_ne [NeZero k] [Fintype Y] (hA : IsAdjInvariantP ρ A)
    (hne : ∀ x y, A x y ↔ x ≠ y) (s : ZMod k) (hg : ρ g = r s) :
    (Nat.card {c : PeriodicChain Y ρ // c ∈ chainsP ρ A hA ∧ g • c = c} : ℤ) =
      (Nat.card {y : Y // g ^ (k / Nat.gcd s.val k) • y = y} - 1) ^ Nat.gcd s.val k +
        (-1) ^ Nat.gcd s.val k * (Nat.card {y : Y // g • y = y} - 1) := by
  classical
  have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨t, m, htm⟩ := rot_data hk0 s.val
  have hD : 0 < Nat.gcd s.val k := Nat.gcd_pos_of_pos_right _ hk0
  have hk : k = Nat.gcd s.val k * (k / Nat.gcd s.val k) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hs : s.val = Nat.gcd s.val k * (s.val / Nat.gcd s.val k) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  rw [card_fixed_rot A g hA s hg hD hk hs htm]
  set D := Nat.gcd s.val k
  set a := k / D
  set b := s.val / D
  have hA' : ∀ x y : FixPow Y g a, A x.1 y.1 ↔ x ≠ y := fun x y => by
    rw [hne, Ne, Ne, Subtype.ext_iff]
  rw [Finset.sum_congr rfl fun x _ => walksTo_congr _ _ (A' := fun x y : FixPow Y g a => x ≠ y)
    (P' := fun y => y ≠ twistPerm Y g a t x) hA' (fun y => hA' _ _) _ _, Nat.cast_sum,
    sum_walksTo_ne_close (A := fun x y : FixPow Y g a => x ≠ y) (fun _ _ => Iff.rfl),
    show D - 1 + 1 = D by omega, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, Nat.card_congr (fixTwistEquiv g htm)]
  obtain ⟨L, hL⟩ : ∃ L, D = L + 1 := ⟨D - 1, by omega⟩
  rw [hL, show L + 1 - 1 = L by omega, pow_succ]
  ring

end Rotation

/-! ## Reflections -/

section Reflection

variable [NeZero k]

lemma fixed_refl_iff (g : G) (s : ZMod k) (hg : ρ g = sr s) (c : PeriodicChain Y ρ) :
    g • c = c ↔ ∀ n : ℤ, (c : ZMod k → Y) ((-n - s.val : ℤ)) = g • (c : ZMod k → Y) n := by
  have hinv : ∀ i, (dihAct k (ρ g))⁻¹ i = -i - s := fun i => by
    rw [hg, Equiv.Perm.inv_def]
    rfl
  constructor
  · intro h n
    have := congrFun h ((-n - s.val : ℤ) : ZMod k)
    rw [periodic_smul_apply, hinv] at this
    push_cast at this ⊢
    rw [← this]
    congr 2
    simp
  · intro h
    funext i
    rw [periodic_smul_apply, hinv]
    have := h (-((i : ZMod k).val : ℤ) - s.val)
    push_cast at this
    simp only [ZMod.natCast_zmod_val, neg_sub, sub_neg_eq_add] at this
    rw [add_sub_cancel_left] at this
    exact this.symm

/-- **Fixed constrained stacks of a reflection** `x ↦ -x - s`, as periodic
sequences: `e (-n - s) = g • e n`. -/
def fixedReflEquiv (hA : IsAdjInvariantP ρ A) (g : G) (s : ZMod k) (hg : ρ g = sr s) :
    {c : PeriodicChain Y ρ // c ∈ chainsP ρ A hA ∧ g • c = c} ≃
      {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - s.val) = g • e n) ∧ ZChained A e} :=
  (Equiv.subtypeEquiv (p := fun c : PeriodicChain Y ρ => c ∈ chainsP ρ A hA ∧ g • c = c)
      (q := fun e : {e : ℤ → Y // ∀ n, e (n + k) = e n} =>
        (∀ n, e.1 (-n - s.val) = g • e.1 n) ∧ ZChained A e.1)
      (zEquiv (Y := Y) (k := k) : PeriodicChain Y ρ ≃ _) fun c => by
    rw [mem_chainsP_iff, fixed_refl_iff g s hg, and_comm]
    rfl).trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun e : ℤ → Y => ∀ n, e (n + k) = e n)
      (fun e => (∀ n, e (-n - s.val) = g • e n) ∧ ZChained A e))

/-- The fixed-point count of a reflection when adjacent rows differ, from
`k`, the axis `s`, `a = |Fix g|` and `b = |Fix g²|`. -/
def reflNe (k s : ℕ) (a b : ℤ) : ℤ :=
  if k % 2 = 1 then a * (b - a) * gW b (k / 2)
  else if s % 2 = 0 then a * a * gW b (k / 2) + (-1) ^ (k / 2) * a
  else (b - a) * (b - a) * gW b (k / 2 - 1) + (-1) ^ (k / 2 - 1) * (b - a)

omit [NeZero k] in
lemma fix2_card (g : G) [Fintype Y] [DecidableEq Y] :
    Fintype.card (Fix2 (fun y : Y => g • y)) = Nat.card {y : Y // (g * g) • y = y} := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by rw [mul_smul])

omit [NeZero k] in
lemma fix2_fixed_card (g : G) [Fintype Y] [DecidableEq Y] :
    (Finset.univ.filter fun x : Fix2 (fun y : Y => g • y) => g • x.1 = x.1).card =
      Nat.card {y : Y // g • y = y} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, by show g • g • y.1 = y.1; rw [y.2, y.2]⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The axis `n ↦ -n - 0` is `n ↦ -n`. -/
def reflZero (h : Y → Y) :
    {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n - 0) = h (e n)) ∧ ZChained A e} ≃
      {e : ℤ → Y // (∀ n, e (n + k) = e n) ∧ (∀ n, e (-n) = h (e n)) ∧ ZChained A e} :=
  Equiv.subtypeEquivRight fun e => by simp only [sub_zero]

open Classical in
omit [NeZero k] in
/-- Walks of `K_b` on the rows fixed by `g²`, between two sets. -/
lemma sum_fix2_ne [Fintype Y] (hne : ∀ x y, A x y ↔ x ≠ y) (g : G)
    (S P : Fix2 (fun y : Y => g • y) → Prop) [DecidablePred S] [DecidablePred P] (L : ℕ) :
    (∑ x, if S x then (walksTo (B2 (fun y : Y => g • y) A) P L x : ℤ) else 0) =
      (Finset.univ.filter S).card * (Finset.univ.filter P).card *
          gW (Fintype.card (Fix2 (fun y : Y => g • y))) L +
        (-1) ^ L * (Finset.univ.filter fun x => S x ∧ P x).card := by
  rw [← sum_walksTo_ne_sets (A := fun x y : Fix2 (fun y : Y => g • y) => x ≠ y) (P := P)
    (hne := fun _ _ => Iff.rfl) (S := S) (L := L)]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact_mod_cast walksTo_congr _ _ (fun x y => by
      show A x.1 y.1 ↔ x ≠ y
      rw [hne, Ne, Ne, Subtype.ext_iff]) (fun _ => Iff.rfl) L x
  · rfl

open Classical in
/-- **Fixed stacks of a reflection when adjacent rows differ**: with
`a = |Fix g|` and `b = |Fix g²|`, `reflNe k s a b`. -/
theorem card_fixed_refl_ne [Fintype Y] (hA : IsAdjInvariantP ρ A)
    (hne : ∀ x y, A x y ↔ x ≠ y) (g : G) (s : ZMod k) (hg : ρ g = sr s) :
    (Nat.card {c : PeriodicChain Y ρ // c ∈ chainsP ρ A hA ∧ g • c = c} : ℤ) =
      reflNe k s.val (Nat.card {y : Y // g • y = y}) (Nat.card {y : Y // (g * g) • y = y}) := by
  have hB : ∀ x y, A x y → A (g • y) (g • x) := fun x y hxy => by
    have := hA g x y hxy
    have hv : dihSign k (ρ g) ≠ 1 := by
      rw [hg]
      exact (by decide : (Z2.v : Multiplicative (ZMod 2)) ≠ 1)
    simpa only [hv, ↓reduceIte] using this
  have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [Nat.card_congr (fixedReflEquiv A hA g s hg)]
  have hb := fix2_card (Y := Y) g
  have ha := fix2_fixed_card (Y := Y) g
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fix2 (fun y : Y => g • y)))) (fun x => g • x.1 = x.1)
  rw [Finset.card_univ, hb, ha] at hc
  have hnf : ∀ x : Fix2 (fun y : Y => g • y), A x.1 (g • x.1) ↔ ¬ g • x.1 = x.1 := fun x => by
    rw [hne, Ne, eq_comm]
  have hnf' : ∀ x : Fix2 (fun y : Y => g • y), A (g • x.1) x.1 ↔ ¬ g • x.1 = x.1 := fun x => by
    rw [hne]
  set a := Nat.card {y : Y // g • y = y}
  set b := Nat.card {y : Y // (g * g) • y = y}
  set nf := (Finset.univ.filter fun x : Fix2 (fun y : Y => g • y) => ¬ g • x.1 = x.1).card
  have hnfz : (nf : ℤ) = b - a := by omega
  unfold reflNe
  rcases Nat.even_or_odd' k with ⟨L, hk | hk⟩
  · rw [show k / 2 = L by omega]
    simp only [show ¬ k % 2 = 1 by omega, ↓reduceIte]
    by_cases hs : s.val % 2 = 0
    · simp only [hs, ↓reduceIte]
      obtain ⟨u, hu⟩ : ∃ u, s.val = 2 * u := ⟨s.val / 2, by omega⟩
      have hm : ((0 : ℤ)) = s.val + 2 * (-(u : ℤ)) + k * 0 := by rw [hu]; push_cast; ring
      rw [Nat.card_congr ((reflMove A (fun y => g • y) k s.val 0 (-u) 0 hm).trans (reflZero A _))]
      subst hk
      rw [card_refl_vertex_vertex A (fun y => g • y) hB L hk0]
      push_cast
      rw [sum_fix2_ne A hne g, ha, hb]
      simp only [and_self, ha]
    · simp only [hs, ↓reduceIte]
      obtain ⟨u, hu⟩ : ∃ u, s.val = 2 * u + 1 := ⟨s.val / 2, by omega⟩
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have hm : ((1 : ℤ)) = s.val + 2 * (-(u : ℤ)) + k * 0 := by rw [hu]; push_cast; ring
      rw [Nat.card_congr (reflMove A (fun y => g • y) k s.val 1 (-u) 0 hm)]
      subst hk
      rw [card_refl_edge_edge A (fun y => g • y) hB L', show L' + 1 - 1 = L' by omega]
      push_cast
      rw [Finset.sum_congr rfl fun x _ => if_congr (hnf' x) rfl rfl,
        Finset.sum_congr rfl fun x _ => by
          rw [walksTo_congr _ _ (A' := B2 (fun y : Y => g • y) A)
            (P' := fun y => ¬ g • y.1 = y.1) (fun _ _ => Iff.rfl) hnf],
        sum_fix2_ne A hne g, hb]
      simp only [and_self]
      rw [hnfz]
  · rw [show k / 2 = L by omega]
    simp only [show k % 2 = 1 by omega, ↓reduceIte]
    obtain ⟨u, j, hj⟩ : ∃ t j : ℤ, (0 : ℤ) = s.val + 2 * t + k * j := by
      rcases Nat.even_or_odd' s.val with ⟨v, hv | hv⟩
      · exact ⟨-v, 0, by rw [hv]; push_cast; ring⟩
      · exact ⟨(L : ℤ) - v, -1, by rw [hv, hk]; push_cast; ring⟩
    rw [Nat.card_congr ((reflMove A (fun y => g • y) k s.val 0 u j hj).trans (reflZero A _))]
    subst hk
    rw [card_refl_vertex_edge A (fun y => g • y) hB L]
    push_cast
    rw [Finset.sum_congr rfl fun x _ => by
          rw [walksTo_congr _ _ (A' := B2 (fun y : Y => g • y) A)
            (P' := fun y => ¬ g • y.1 = y.1) (fun _ _ => Iff.rfl) hnf],
        sum_fix2_ne A hne g, ha, hb]
    have h0 : (Finset.univ.filter fun x : Fix2 (fun y : Y => g • y) =>
        g • x.1 = x.1 ∧ ¬ g • x.1 = x.1).card = 0 := by simp
    rw [h0, hnfz]
    ring

end Reflection

/-! ## Burnside when adjacent rows differ -/

/-- The fixed-point count of `g` on periodic stacks whose adjacent rows
differ: for a rotation by `s`, `(m − 1)^D + (−1)^D (f − 1)`; for a
reflection, `reflNe`. Only the numbers of rows fixed by `g`, `g²` and
`g ^ (k / D)` enter. -/
noncomputable def periodicNeTerm (ρ : G →* DihedralGroup k) (g : G) : ℤ :=
  match ρ g with
  | r s => (Nat.card {y : Y // g ^ (k / Nat.gcd s.val k) • y = y} - 1) ^ Nat.gcd s.val k +
      (-1) ^ Nat.gcd s.val k * (Nat.card {y : Y // g • y = y} - 1)
  | sr s => reflNe k s.val (Nat.card {y : Y // g • y = y}) (Nat.card {y : Y // (g * g) • y = y})

/-- The fixed constrained periodic stacks of `g` when adjacent rows differ. -/
theorem card_fixed_periodic_ne [Fintype Y] [NeZero k] (hA : IsAdjInvariantP ρ A)
    (hne : ∀ x y, A x y ↔ x ≠ y) (g : G) :
    (Nat.card {c : PeriodicChain Y ρ // c ∈ chainsP ρ A hA ∧ g • c = c} : ℤ) =
      periodicNeTerm (Y := Y) ρ g := by
  unfold periodicNeTerm
  split
  · next s hs => exact card_fixed_rot_ne A g hA hne s hs
  · next s hs => exact card_fixed_refl_ne A hA hne g s hs

/-- **Periodic stacks whose adjacent rows differ (polytypes)**: Burnside
with the closed fixed-point counts of rotations and reflections. -/
theorem burnside_periodic_ne [Fintype G] [Fintype Y] [NeZero k] (hA : IsAdjInvariantP ρ A)
    (hne : ∀ x y, A x y ↔ x ≠ y) :
    (Nat.card (Quotient (MulAction.orbitRel G (chainsP ρ A hA))) * Nat.card G : ℤ) =
      ∑ g : G, periodicNeTerm (Y := Y) ρ g := by
  rw [← Nat.cast_mul, burnside_periodic A hA, Nat.cast_sum]
  exact Finset.sum_congr rfl fun g _ => card_fixed_periodic_ne A hA hne g

end Strata.Framework
