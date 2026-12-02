module

public import Strata.Instances.PbO.Displacements

/-!
# FeSe-type layers with Fe displaced in the plane

Two illustrative distortions of the FeSe-type layer on the displacement
cell: both Fe atoms displaced along `+x` (**polar**), or along `+x` and
`−x` (**antipolar**). Each has `q = 16` positions in the cell, against
`q = 4` for the undistorted layer: the displacement breaks the fourfold
axis and the mirror through it.

The two lie in different orbits of the scaffold group
(`polar_not_antipolar`), yet they have the same profile, hence **the same
number of stacks for every number of layers** (`orbits_antipolar_eq`),
as the adjacent-planar and diagonal-buckled options of the square cell.
For `n ≥ 2`:

  `64 · N = 16ⁿ + 2·8ⁿ + 16^⌊n/2⌋·16^(n mod 2) + 2·16^⌊n/2⌋·8^(n mod 2)
            + 17·16^⌊n/2⌋·0^(n mod 2)`,

that is 11, 88, 1232 for `n = 2, 3, 4`.

## Main definitions

- `polarRow`, `antipolarRow` and their row systems.

## Main results

- `card_polarRows`, `card_antipolarRows`: `q = 16`.
- `polar_not_antipolar`: different orbits.
- **`orbits_polar`**: the closed form; **`orbits_antipolar_eq`**: the same
  count as the polar layers.

## References

- [ADR-0017](../../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Instances.PbO

open Strata.Framework

instance : Fintype (lSpec (Fin 3)).A := inferInstanceAs (Fintype (dispModel.Config (Fin 3)))

/-- Se above the plane, in the displacement cell. -/
def seUpD : dispModel.Config (Fin 3) := vert (Fin 3) seUp

/-- Se below the plane, in the displacement cell. -/
def seDownD : dispModel.Config (Fin 3) := vert (Fin 3) seDown

/-- **Polar**: both Fe displaced along `+x`. -/
def polarRow : (lSpec (Fin 3)).Row := ![feLat 0, seUpD, feLat 0, seDownD]

/-- **Antipolar**: Fe at `(0,0)` displaced along `+x`, at `(½,½)` along `−x`. -/
def antipolarRow : (lSpec (Fin 3)).Row := ![feLat 0, seUpD, feLat 2, seDownD]

abbrev polarRows : RowSystem (lSpec (Fin 3)) :=
  RowSystem.generated (({polarRow} : Finset (lSpec (Fin 3)).Row) : Set (lSpec (Fin 3)).Row)

abbrev antipolarRows : RowSystem (lSpec (Fin 3)) :=
  RowSystem.generated (({antipolarRow} : Finset (lSpec (Fin 3)).Row) : Set (lSpec (Fin 3)).Row)

/-- **`q = 16`** for the polar layers. -/
theorem card_polarRows : (Finset.univ.filter (· ∈ polarRows)).card = 16 := by
  rw [ColumnarSpec.card_generated_singleton]
  decide +kernel

/-- **`q = 16`** for the antipolar layers. -/
theorem card_antipolarRows : (Finset.univ.filter (· ∈ antipolarRows)).card = 16 := by
  rw [ColumnarSpec.card_generated_singleton]
  decide +kernel

/-- **Polar and antipolar layers are not related by any symmetry of the
scaffold.** -/
theorem polar_not_antipolar : ∀ g : (lSpec (Fin 3)).G, g • polarRow ≠ antipolarRow := by
  decide +kernel

/-- The profile of the polar (and antipolar) layers. -/
def profilePolar : Multiset (Bool × ℕ × ℕ) :=
  Multiset.replicate 1 (true, 16, 16) + Multiset.replicate 2 (true, 8, 16) +
  Multiset.replicate 1 (false, 16, 16) + Multiset.replicate 2 (false, 8, 16) +
  Multiset.replicate 12 (true, 0, 0) + Multiset.replicate 12 (false, 0, 0) +
  Multiset.replicate 17 (true, 0, 16) + Multiset.replicate 17 (false, 0, 16)

theorem profile_polar :
    (Finset.univ : Finset (lSpec (Fin 3)).G).val.map ((lSpec (Fin 3)).profile eps polarRows) =
      profilePolar :=
  (ColumnarSpec.profile_eq_orbit eps polarRows polarRow
    (fun _ => ColumnarSpec.mem_generated_singleton)).trans (by decide +kernel)

theorem profile_antipolar :
    (Finset.univ : Finset (lSpec (Fin 3)).G).val.map ((lSpec (Fin 3)).profile eps antipolarRows) =
      profilePolar :=
  (ColumnarSpec.profile_eq_orbit eps antipolarRows antipolarRow
    (fun _ => ColumnarSpec.mem_generated_singleton)).trans (by decide +kernel)

lemma natCard_lSpec_G : Nat.card (lSpec (Fin 3)).G = 64 :=
  Nat.card_eq_fintype_card.trans card_G

/-- **Same profile, same counts**: for every number of layers, as many
stacks of antipolar layers as of polar ones. -/
theorem orbits_antipolar_eq (n : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (lSpec (Fin 3)).G (antipolarRows.chains n))) =
      Nat.card (Quotient (MulAction.orbitRel (lSpec (Fin 3)).G (polarRows.chains n))) := by
  have h1 := (lSpec (Fin 3)).burnside_profile eps antipolarRows (pboSpec_isFlip _ _ _) n
  have h2 := (lSpec (Fin 3)).burnside_profile eps polarRows (pboSpec_isFlip _ _ _) n
  rw [profile_antipolar, natCard_lSpec_G] at h1
  rw [profile_polar, natCard_lSpec_G] at h2
  omega

variable (n : ℕ) (hn : 2 ≤ n)
include hn

lemma sum_profilePolar : (profilePolar.map (ColumnarSpec.fixOfProfile n)).sum =
    16 ^ n + 2 * 8 ^ n + 16 ^ (n / 2) * 16 ^ (n % 2) + 2 * (16 ^ (n / 2) * 8 ^ (n % 2)) +
      17 * (16 ^ (n / 2) * 0 ^ (n % 2)) := by
  have zp : (0 : ℕ) ^ n = 0 := zero_pow (by omega)
  have zph : (0 : ℕ) ^ (n / 2) = 0 := zero_pow (by omega)
  simp only [profilePolar, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, ColumnarSpec.fixOfProfile, ite_true, Bool.false_eq_true, ite_false,
    smul_eq_mul, zp, zph, zero_mul]
  ring

/-- **Stacks of polar layers.** -/
theorem orbits_polar :
    Nat.card (Quotient (MulAction.orbitRel (lSpec (Fin 3)).G (polarRows.chains n))) * 64 =
      16 ^ n + 2 * 8 ^ n + 16 ^ (n / 2) * 16 ^ (n % 2) + 2 * (16 ^ (n / 2) * 8 ^ (n % 2)) +
        17 * (16 ^ (n / 2) * 0 ^ (n % 2)) := by
  have h := (lSpec (Fin 3)).burnside_profile eps polarRows (pboSpec_isFlip _ _ _) n
  rwa [natCard_lSpec_G, profile_polar, sum_profilePolar n hn] at h

end Strata.Instances.PbO
