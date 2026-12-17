module

public import Strata.Instances.PbO.Vertical

/-!
# Stacks of FeSe-type and Janus layers

Orbit counts of stacks of `n` layers on the PbO-type cell, under the
group of the scaffold (order 64), through the profile of each row system
(`ColumnarSpec.burnside_profile`). The profiles are computed by the
kernel on the group (`orbitFix`), not on the rows.

For `n ≥ 2`:

- FeSe-type layers: `16 · N = 4ⁿ + 2·2ⁿ + 4^⌊n/2⌋·4^(n mod 2)
  + 3·4^⌊n/2⌋·0^(n mod 2) + 2·4^⌊n/2⌋·2^(n mod 2)`, the formula of the
  adjacent-planar option of the square cell (`Square.orbits_adjP`):
  3, 7, 24 for `n = 2, 3, 4`.
- Janus layers: `16 · N = 8ⁿ + 2·4ⁿ + 6·8^⌊n/2⌋·0^(n mod 2)`:
  9, 40, 312 for `n = 2, 3, 4`.

## Main results

- `profile_fese`, `profile_janus`: the profiles, as multisets.
- **`orbits_fese`**, **`orbits_janus`**: the closed forms.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.PbO

open Strata.Framework

/-- The profile of the FeSe-type rows. -/
def profileFeSe : Multiset (Bool × ℕ × ℕ) :=
  Multiset.replicate 4 (true, 4, 4) + Multiset.replicate 4 (false, 4, 4) +
  Multiset.replicate 8 (true, 0, 0) + Multiset.replicate 8 (false, 0, 0) +
  Multiset.replicate 8 (true, 2, 4) + Multiset.replicate 8 (false, 2, 4) +
  Multiset.replicate 12 (true, 0, 4) + Multiset.replicate 12 (false, 0, 4)

/-- The profile of the Janus rows: no element that turns the stack over
fixes a Janus row. -/
def profileJanus : Multiset (Bool × ℕ × ℕ) :=
  Multiset.replicate 4 (true, 8, 8) + Multiset.replicate 8 (true, 0, 0) +
  Multiset.replicate 8 (false, 0, 0) + Multiset.replicate 8 (true, 4, 8) +
  Multiset.replicate 12 (true, 0, 8) + Multiset.replicate 24 (false, 0, 8)

theorem profile_fese :
    (Finset.univ : Finset (vSpec (Fin 3)).G).val.map ((vSpec (Fin 3)).profile eps feseRows) =
      profileFeSe :=
  (ColumnarSpec.profile_eq_orbit eps feseRows feseRow (fun _ => ColumnarSpec.mem_generated_singleton)).trans
    (by decide +kernel)

theorem profile_janus :
    (Finset.univ : Finset (vSpec (Fin 3)).G).val.map ((vSpec (Fin 3)).profile eps janusRows) =
      profileJanus :=
  (ColumnarSpec.profile_eq_orbit eps janusRows janusRow (fun _ => ColumnarSpec.mem_generated_singleton)).trans
    (by decide +kernel)

lemma natCard_vSpec_G : Nat.card (vSpec (Fin 3)).G = 64 :=
  Nat.card_eq_fintype_card.trans card_G

variable (n : ℕ) (hn : 2 ≤ n)
include hn

private lemma zp : (0 : ℕ) ^ n = 0 := zero_pow (by omega)
private lemma zph : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)

lemma sum_profileFeSe : (profileFeSe.map (ColumnarSpec.fixOfProfile n)).sum =
    4 * (4 ^ n + 2 * 2 ^ n + 4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
      2 * (4 ^ (n / 2) * 2 ^ (n % 2))) := by
  simp only [profileFeSe, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, ColumnarSpec.fixOfProfile, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul, zp n hn, zph n hn, zero_mul]
  ring

lemma sum_profileJanus : (profileJanus.map (ColumnarSpec.fixOfProfile n)).sum =
    4 * (8 ^ n + 2 * 4 ^ n + 6 * (8 ^ (n / 2) * 0 ^ (n % 2))) := by
  simp only [profileJanus, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, ColumnarSpec.fixOfProfile, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul, zp n hn, zph n hn, zero_mul]
  ring

/-- **Stacks of FeSe-type layers**: the count of the adjacent-planar option
of the square cell. -/
theorem orbits_fese :
    Nat.card (Quotient (MulAction.orbitRel (vSpec (Fin 3)).G (feseRows.chains n))) * 16 =
      4 ^ n + 2 * 2 ^ n + 4 ^ (n / 2) * 4 ^ (n % 2) + 3 * (4 ^ (n / 2) * 0 ^ (n % 2)) +
        2 * (4 ^ (n / 2) * 2 ^ (n % 2)) := by
  have h := (vSpec (Fin 3)).burnside_profile eps feseRows (pboSpec_isFlip _ _ _) n
  rw [natCard_vSpec_G, profile_fese, sum_profileFeSe n hn] at h
  omega

/-- **Stacks of Janus layers.** -/
theorem orbits_janus :
    Nat.card (Quotient (MulAction.orbitRel (vSpec (Fin 3)).G (janusRows.chains n))) * 16 =
      8 ^ n + 2 * 4 ^ n + 6 * (8 ^ (n / 2) * 0 ^ (n % 2)) := by
  have h := (vSpec (Fin 3)).burnside_profile eps janusRows (pboSpec_isFlip _ _ _) n
  rw [natCard_vSpec_G, profile_janus, sum_profileJanus n hn] at h
  omega

end Strata.Instances.PbO
