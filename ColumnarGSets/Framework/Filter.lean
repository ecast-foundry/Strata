module

public import ColumnarGSets.Framework.Product
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Finset.Image
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Filter: the canonical filtering algorithm (paper §7)

The **canonical filtering problem** (paper `def:problem`): given a list `S`
of candidates in a `G`-set, extract a sublist `S'` with

- **completeness**: every candidate is equivalent to some element of `S'`;
- **non-redundancy**: no two entries of `S'` are equivalent.

The algorithm (paper `alg:filter`) keeps, for each canonical key `κ a`, the
first candidate that produces it: a dictionary lookup instead of `m²`
pairwise orbit tests. It is written here as a pure function on lists,
for an arbitrary key, and then specialized to `κ`.

## Main definitions

- `filterByKey key l`: keep the first element of `l` with each value of
  `key` (the dictionary of `alg:filter`).
- `filterCanonical G l := filterByKey (κ G) l`.

## Main results

For any key:
- `filterByKey_sublist`: the output is a sublist of the input.
- `nodup_map_filterByKey`: the output has pairwise distinct keys.
- `exists_mem_filterByKey`: every input has an output with the same key.
- `mem_map_filterByKey`: the output realizes exactly the keys of the input.

For `κ` (paper Theorem `thm:correct`):
- **`filterCanonical_complete`**, **`filterCanonical_nonredundant`**:
  correctness, for any finite group acting on a linearly ordered set.
- `filterByKey_κList`: the computable key (`κList`, paper `alg:key`) gives
  the same output when its list contains the whole group.
- `filterByKey_fast`: the fast key `min_{t ∈ K} κ_P (t • a)` of Theorem 3.11
  (paper `rem:fast-algorithm`) gives the same output, for `G = P × K`.
- **`length_filterCanonical`**: when every element of `X` is a candidate,
  the output has exactly `|X / G|` elements (the number given by Burnside).

The running-time claim `O(m · |K| · k)` needs a cost model and is not
formalized; correctness is.

## References

- Paper §7 (`def:problem`, `subsec:pairwise`), App. `app:algorithms`
  (`alg:filter`, `alg:key`, `rem:fast-algorithm`), Thm `thm:correct`.
- Replaced the placeholder `Algorithm.lean` (removed).
-/

@[expose] public section

namespace ColumnarGSets.Framework

/-! ## Filtering by an arbitrary key -/

section Key

variable {X Y : Type*} [DecidableEq Y] (key : X → Y)

/-- Scan the list, keeping an element iff its key has not been seen. -/
def filterAux : List Y → List X → List X
  | _, [] => []
  | seen, a :: l => if key a ∈ seen then filterAux seen l else a :: filterAux (key a :: seen) l

/-- **The filter**: keep the first element with each key. -/
def filterByKey (l : List X) : List X := filterAux key [] l

lemma filterAux_sublist : ∀ (seen : List Y) (l : List X), (filterAux key seen l).Sublist l
  | _, [] => List.Sublist.slnil
  | seen, a :: l => by
    unfold filterAux
    split_ifs
    · exact (filterAux_sublist seen l).cons a
    · exact (filterAux_sublist _ l).cons_cons a

lemma filterAux_spec : ∀ (seen : List Y) (l : List X),
    ((filterAux key seen l).map key).Nodup ∧ ∀ b ∈ filterAux key seen l, key b ∉ seen
  | _, [] => by simp [filterAux]
  | seen, a :: l => by
    unfold filterAux
    split_ifs with h
    · exact filterAux_spec seen l
    · obtain ⟨hnd, hns⟩ := filterAux_spec (key a :: seen) l
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, hnd⟩
        obtain ⟨b, hb, hkb⟩ := List.mem_map.1 hmem
        exact hns b hb (by rw [hkb]; exact List.mem_cons_self)
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h
        · exact fun hs => hns b hb (List.mem_cons_of_mem _ hs)

lemma filterAux_cover : ∀ (seen : List Y) (l : List X), ∀ a ∈ l,
    key a ∈ seen ∨ ∃ b ∈ filterAux key seen l, key b = key a
  | _, [] => by simp
  | seen, c :: l => by
    intro a ha
    unfold filterAux
    split_ifs with h
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact Or.inl h
      · exact filterAux_cover seen l a ha
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
      · rcases filterAux_cover (key c :: seen) l a ha with hs | ⟨b, hb, hkb⟩
        · rcases List.mem_cons.1 hs with hc | hs
          · exact Or.inr ⟨c, List.mem_cons_self, hc.symm⟩
          · exact Or.inl hs
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hkb⟩

/-- The output is a sublist of the input. -/
theorem filterByKey_sublist (l : List X) : (filterByKey key l).Sublist l :=
  filterAux_sublist key [] l

/-- The output has pairwise distinct keys. -/
theorem nodup_map_filterByKey (l : List X) : ((filterByKey key l).map key).Nodup :=
  (filterAux_spec key [] l).1

/-- Every input has an output with the same key. -/
theorem exists_mem_filterByKey {l : List X} {a : X} (ha : a ∈ l) :
    ∃ b ∈ filterByKey key l, key b = key a :=
  (filterAux_cover key [] l a ha).resolve_left (List.not_mem_nil)

/-- The output realizes exactly the keys of the input. -/
theorem mem_map_filterByKey (l : List X) (y : Y) :
    y ∈ (filterByKey key l).map key ↔ y ∈ l.map key := by
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact List.mem_map_of_mem ((filterByKey_sublist key l).subset hb)
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    obtain ⟨b, hb, hkb⟩ := exists_mem_filterByKey key ha
    exact List.mem_map.2 ⟨b, hb, hkb⟩

end Key

/-! ## Canonical filtering -/

section Canonical

variable (G : Type*) {X : Type*} [Group G] [Fintype G] [MulAction G X] [LinearOrder X]

/-- **Canonical filtering** (paper `alg:filter`): one representative per
equivalence class present in the list. -/
def filterCanonical (l : List X) : List X := filterByKey (κ G) l

variable {G}

/-- **Completeness**: every candidate is equivalent to a kept one. -/
theorem filterCanonical_complete {l : List X} {a : X} (ha : a ∈ l) :
    ∃ b ∈ filterCanonical G l, ∃ g : G, g • a = b := by
  obtain ⟨b, hb, hk⟩ := exists_mem_filterByKey (κ G) ha
  exact ⟨b, hb, (κ_eq_iff a b).1 hk.symm⟩

/-- **Non-redundancy**: no two kept entries are equivalent. -/
theorem filterCanonical_nonredundant (l : List X) :
    (filterCanonical G l).Pairwise fun a b => ¬ ∃ g : G, g • a = b := by
  have h := nodup_map_filterByKey (κ G) l
  rw [List.Nodup, List.pairwise_map] at h
  exact h.imp fun hne heq => hne ((κ_eq_iff _ _).2 heq)

/-- The output is a sublist of the candidates. -/
theorem filterCanonical_sublist (l : List X) : (filterCanonical G l).Sublist l :=
  filterByKey_sublist _ l

/-- **The computable key gives the same output** (paper `alg:key`), as soon
as its list of group elements is complete. -/
theorem filterByKey_κList (elems : List G) (helems : ∀ g : G, g ∈ elems) (l : List X) :
    filterByKey (κList elems) l = filterCanonical G l := by
  unfold filterCanonical
  congr 1
  funext a
  exact κList_eq_κ elems helems a

/-- **Counting**: if every element of `X` is a candidate, the filter keeps
exactly one element per orbit. -/
theorem length_filterCanonical [Fintype X] {l : List X} (hl : ∀ x, x ∈ l) :
    (filterCanonical G l).length = Nat.card (Quotient (MulAction.orbitRel G X)) := by
  classical
  -- the kept keys are the image of `κ`
  have hkeys : ((filterCanonical G l).map (κ G)).toFinset = Finset.univ.image (κ G : X → X) := by
    ext y
    rw [List.mem_toFinset, filterCanonical, mem_map_filterByKey, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 h
      exact ⟨a, Finset.mem_univ _, rfl⟩
    · rintro ⟨a, _, rfl⟩
      exact List.mem_map_of_mem (hl a)
  have hlen : (filterCanonical G l).length = (Finset.univ.image (κ G : X → X)).card := by
    have hnd : ((filterCanonical G l).map (κ G)).Nodup := nodup_map_filterByKey (κ G) l
    rw [← hkeys, List.toFinset_card_of_nodup hnd, List.length_map]
  -- orbits correspond to values of `κ`
  let e : Quotient (MulAction.orbitRel G X) → Finset.univ.image (κ G : X → X) :=
    Quotient.lift (fun x => ⟨κ G x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
      (fun a b h => Subtype.ext ((κ_eq_iff_orbitRel a b).2 h))
  have he : Function.Bijective e := by
    constructor
    · intro p q hpq
      induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      exact Quotient.sound ((κ_eq_iff_orbitRel _ _).1 (congrArg Subtype.val hpq))
    · rintro ⟨y, hy⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨Quotient.mk _ a, rfl⟩
  rw [hlen, Nat.card_congr (Equiv.ofBijective e he), Nat.card_eq_fintype_card,
    Fintype.card_coe]

end Canonical

/-! ## The fast key of Theorem 3.11 -/

section Fast

variable {P K X : Type*} [Group P] [Group K] [Fintype P] [Fintype K]
  [MulAction (P × K) X] [LinearOrder X]

/-- **The fast key gives the same output** (paper `rem:fast-algorithm`):
`min_{t ∈ K} κ_P (t • a)`, `|K|` canonical forms under `P` instead of a
scan of `P × K`. -/
theorem filterByKey_fast (l : List X) :
    filterByKey (fun a : X => Finset.univ.inf' Finset.univ_nonempty
      (fun t : K => κP P K ((((1, t) : P × K) • a : X)))) l = filterCanonical (P × K) l := by
  unfold filterCanonical
  congr 1
  funext a
  exact (κ_prod a).symm

end Fast

end ColumnarGSets.Framework
