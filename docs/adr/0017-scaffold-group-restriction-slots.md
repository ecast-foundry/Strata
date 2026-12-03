# ADR 0017: The scaffold group, restriction to subgroups, and slot models acted on by one group

## Status
Accepted (2026-12-02). §1–3 implemented; this closes phase 4 of
ADR-0016 (2026-12-02). §4 taken up by
[ADR-0018](0018-polya-de-bruijn-bridge.md) (phase 1 implemented 2026-12-02).

## Context

ADR-0016 introduced `ColumnarSpec` with one group `G` and three
homomorphisms, motivated by FeSe/PbO-type layers, whose flip permutes the
sites. A closer look at the geometry (2026-12-02) changed what that case
needs.

In projection, the FeSe cell (P4/nmm, Fe on 2a, Se on 2c) has four
occupied positions, `(0,0)`, `(½,½)` (Fe) and `(½,0)`, `(0,½)` (Se): the
square net of side `a/2`. If the group is that of the **scaffold** (the
net of positions with its symmetric set of heights), as for JAM, it
contains the pure mirror `m_z`, which fixes every site, and its action on
the four positions is `D₄` (the square cell of `Instances/Square/`).
FeSe with vertical buckling only is then a product spec: one more option
of the square cell. The `n`-glide permutes sites, but `m_z` is also in
the group.

The one-group framework is indispensable when the in-plane symmetries act
on the atoms, which happens as soon as atoms may be displaced **within**
the plane (1T′-type dimerization, puckered SnSe/GeS layers, in-plane
displacements in the FeSe family): a rotation turns the displacement
vectors. A product spec forbids it (its `tokenAct` comes from `K` only).
The action on the atoms is still independent of the site: it is the
linear part of the operation.

Two choices of group were considered for the FeSe-type cell:

1. **The group of one layer** (the layer group of FeSe modulo
   translations, order 16): two stacks that differ only by the registry
   (where the origin is) count as different.
2. **The group of the scaffold** (`T ⋊ 4/mmm`, `T = (ℤ/2)²` the
   translations by half a lattice vector, order 64): registries are
   identified.

The layer group is a subgroup of the scaffold group (the stabilizer of
the FeSe row), and restricting a `G`-set to a subgroup is immediate. So
the scaffold group yields both counts, and the converse would need a
larger group to be built.

## Decision

### 1. Restriction to a subgroup

`Strata/Framework/Restrict.lean`:

```lean
def ColumnarSpec.restrict (S : ColumnarSpec) (H : Subgroup S.G) : ColumnarSpec
-- G := H; each action composed with H.subtype
def RowSystem.restrict (R : RowSystem S) (H : Subgroup S.G) : RowSystem (S.restrict H)
```

The chains of `S.restrict H` are those of `S`, and `h • c` is the action
of `(h : G)`. Every criterion of equivalence (with or without
reflections, flips, changes of registry; the symmetry left by a
substrate) is a subgroup, and every general result applies to it. Results:
the `G`-orbits are unions of `H`-orbits, so there are at least as many
`H`-orbits (`card_orbits_le_restrict`); a flip spec restricts to a flip
spec (`IsFlip.restrict`).

### 2. Slot models acted on by one group

`SlotModel` (`Alphabets/Slots.lean`) already lets any group `K` act on
the slots. `SlotModel.toColumnarSpec` builds a `ColumnarSpec` whose atoms
are the configurations of the slots, with `G` acting on them through a
homomorphism `lin : G →* M.K` (the linear part: the point group acting on
displacement vectors). The site action and the layer action are given
separately. `SlotModel.toSpec` (the product case) is unchanged.

### 3. The FeSe/PbO-type cell

- Sites: the four positions of the `a/2` net in the `a` cell, with no
  species attached (species are data of the alphabet), so FeSe, FeTe, FeS,
  PbO, SnO, LiOH, the FeAs layer of LiFeAs, Janus FeSeTe, ordered
  substitutions and vacancies are all row systems of one spec.
- Group: `T ⋊ 4/mmm` (order 64), acting on the sites as `D₄` (not
  faithfully: `C₂z` fixes the sites but turns the in-plane displacements),
  on the atoms through its linear part, on the layers through
  `ε` = "inverts `z`". A flip spec (`IsFlip ε`).
- Alphabet: a slot model with a set `D` of displacement vectors closed
  under 4/mmm, a set of species and a compatibility relation. `D = {0, ±z}`
  is vertical buckling; `{0, ±x, ±y, ±z}` adds in-plane displacements;
  several slots per column give layers made of several sublayers
  (BiOCl-type).
- Consistency check: with `D` vertical only, the orbit counts agree with
  those of the square cell (order 16).

Implemented (2026-12-02), `Strata/Instances/PbO/`:

- `Group.lean`: the group as a **fibre product**. An element is determined
  by its action on the sites (`s ∈ D₄`) and its in-plane linear part
  (`R ∈ D₄`), and the sites see `R` only through whether it exchanges the
  axes; so `G = {(s, R) | ℓ s = χ R} × ⟨m_z⟩`, of order 64 (`card_G`,
  by `decide`). This avoids a semidirect product: everything is a
  subgroup of `D₄ × D₄ × ℤ/2`. Results: the site action is onto `D₄`
  (`exists_siteAct`), `C₂z` fixes the sites but not the displacements
  (`c2z_siteAct`, `c2z_lin`), `G` maps onto the group of the square cell
  (`toSquare_surjective`), and `pboSpec M Atom lin'` is a flip spec
  through `eps` (`pboSpec_isFlip`).
- `Vertical.lean`: the consistency check, **`card_orbits_vertical`**:
  with vertical slots, every row system of the square cell has the same
  number of orbits on the PbO-type cell, for every `n` (orbit transport
  along `G ↠ D₄ × ℤ/2`). FeSe-type and Janus rows as row systems
  generated by one row (`q = 4`, `q = 8`).
- `Stacks.lean`: **`orbits_fese`**, **`orbits_janus`**: closed forms for
  `n ≥ 2` through the profile, computed by the kernel on the group
  (`ColumnarSpec.profile_eq_orbit`, about a minute each). FeSe gives the
  formula of the adjacent-planar square option (3, 7, 24 for
  `n = 2, 3, 4`); Janus gives `16 N = 8ⁿ + 2·4ⁿ + 6·8^⌊n/2⌋·0^(n mod 2)`
  (9, 40, 312).

- `Displacements.lean`: the displacement slots `D = {0, ±z, ±x, ±y}`
  under 4/mmm (`SlotModel.ofMulAction`; two atoms may share a column only
  at `±z`, as for the heights), the cell `lSpec` with the whole point group
  acting on the atoms; `C₂z` fixes the sites and moves the atoms
  (`c2z_moves`). The vertical model embeds (`vert`), and
  **`card_orbits_vertRows`** keeps every count, through a general change of
  alphabet (`Framework/AlphabetMap.lean`: `withAlphabet`, `RowSystem.map`,
  `card_orbits_map` for an injective equivariant map of alphabets). So the
  square cell, the vertical PbO-type cell and the displacement cell agree on
  every vertical option.
- `Lateral.lean`: FeSe-type layers with both Fe displaced along `+x`
  (polar) or along `±x` (antipolar), illustrative. `q = 16` each; different
  orbits (`polar_not_antipolar`) but the same profile, hence the same
  number of stacks for every `n` (`orbits_antipolar_eq`); closed form
  `orbits_polar` (11, 88, 1232 for `n = 2, 3, 4`).

- `LayerGroup.lean`: the group of one layer as the stabilizer of its row
  in the scaffold group (order 16 for FeSe, P4/nmm; order 8 for Janus,
  P4mm, which nothing turns over). The restriction has the same rows, so
  its profile is the scaffold's on the subgroup (`profile_restrict`, by
  `rfl`). Closed forms for every `n`: FeSe `4N = 4ⁿ + 2ⁿ +
  4^⌊n/2⌋·4^(n mod 2) + 4^⌊n/2⌋·2^(n mod 2)`, Janus `2N = 8ⁿ + 4ⁿ`.
  **Observation**: `n` FeSe layers up to their layer group are as many as
  `n + 1` up to the scaffold group (`orbits_fese_layer_eq_succ`, proved
  from the two closed forms; not true for Janus).
- `Substrate.lean` and `Framework/Substrate.lean`: what is behind the
  shift. For `G` transitive on `X` with stabilizer `H`, the `G`-orbits of
  `X × Y` are the `H`-orbits of `Y` (`card_orbits_prod_eq_stabilizer`), so
  **registries distinguished = a stack on a substrate layer**, the
  substrate kept out of the reversal (`orbits_fese_layer_eq_substrate`).
  A substrate is not one more layer: (substrate, 1 layer) and 2 layers are
  not isomorphic `G`-sets, since the `n`-glide fixes 16 of the former and
  4 of the latter (`not_equiv_substrate`). The shift is an equality of
  Burnside sums (for odd `n`, the `n`-glide class and the class with
  profile `(0, 4)` cancel), not a bijection.

- `Twist.lean` and `Framework/Twist.lean`: the polar and antipolar rows
  are not isomorphic `G`-sets (non-conjugate stabilizers,
  `not_equiv_polar_antipolar`; nor a Gassmann pair: their fixed-row counts
  differ at two elements). They are isomorphic up to an automorphism of
  `G`: `swapMzInv` multiplies each element that turns the stack over by the
  central `C₂z` (it exchanges `m_z` and the inversion), keeps the actions
  on sites and layers, and carries one stabilizer onto the other. In
  general (`ColumnarSpec.card_orbits_twist`), two one-orbit row systems
  whose stabilizers correspond under an automorphism that keeps the layer
  action have the same counts for every `n`; so the equal counts of
  `Lateral.lean` get a bijective proof (`orbits_antipolar_eq'`).

- `Instances/Square/Twist.lean`: the same mechanism explains the equal
  counts of the adjacent-planar and diagonal-buckled options of the square
  cell (never isomorphic `G`-sets): `sqTwist` (outer automorphism of `D₄`
  on the reflections, `m_z ↦ m_z · C₂`) carries one stabilizer onto the
  other, so `card_orbits_twist`, generalized to two specs (`α : S.G ≃*
  S'.G`; here the alphabets differ), gives `orbits_adjP_eq_diagB`. A
  brute-force search finds exactly two such automorphisms of `D₄ × ℤ/2`
  preserving the `ℤ/2` factor (differing by an inner one).

- **Not every equality of counts comes from an isomorphism of groups**
  (`Instances/JAM/NoTwist.lean`, `no_twist_BPL_BU`). BPL and BU have equal
  counts for every `n ≥ 2`, but no isomorphism `S₃ × ℤ/2 ≃* S₃ × ℤ/2`
  carries one stabilizer onto the other: every automorphism fixes the
  central `v`, which fixes every BPL row and no BU row. Survey of the
  library: the rectangle's planar options are pairwise twisted-isomorphic,
  and so are its buckled options (although these are honestly isomorphic
  only for even `n`); the square's adjP/diagB and the PbO polar/antipolar
  pairs are twisted-isomorphic; JAM's BPL/BU is not. All formalized.

- `Instances/Rectangle/Twist.lean`: the rectangle's twists. The three
  non-identity elements of `D₂ ≅ (ℤ/2)²` are the symmetries keeping the
  long-edge, short-edge and diagonal pairs; `swapD2 a b × id` (an outer
  automorphism: `D₂` is abelian) exchanges two of them, keeps the actions
  on layers and atoms (both through `ℤ/2`), and carries one stabilizer onto
  the other, in both families: six equalities of counts by twisted
  bijections (`orbits_longP_eq_shortP`, …, `orbits_shortB_eq_diagB`).

  So equal counts arise in three ways: (1) an isomorphism of groups
  matching the stabilizers, a bijection for every `n`; (2) BPL/BU:
  isomorphic for even `n`, for odd `n` an equality of Burnside sums with no
  bijection, twisted or not; (3) the FeSe shift: an equality of sums
  between different numbers of layers.

Out of scope: supercells (√2×√2 stripe orders, √5×√5 vacancy order of
K₂Fe₄Se₅): each is another `r` and another group, i.e. another instance.

### 4. Open direction

A columnar `G`-set is the `G`-set of maps `Fin k × Fin r → A`, with `G`
acting on the indices (layers × sites) and on the values (atoms): the
exponential action of Pólya–de Bruijn enumeration. A bridge lemma to
that action would connect the framework to Pólya enumeration in general
(colourings, necklaces, combinatorial species). Not done here.

## Consequences

### Positive
- The choice of equivalence becomes a choice of subgroup; the tables of
  marks and subgroup classifications compare the resulting counts.
- In-plane displacements become expressible, with the same alphabet
  machinery (Theorem A) as vertical buckling.

### Negative
- A group of order 64 and larger alphabets: kernel computations must go
  through the group (`orbitFix`), not through all rows.

### Neutral
- ADR-0016's motivating example (FeSe) is, with vertical buckling only, a
  product case; the one-group framework is motivated by in-plane
  displacements and by restriction to subgroups that do not split.

## References

- `Strata/Framework/Restrict.lean`, `Strata/Framework/AlphabetMap.lean`,
  `Strata/Framework/Substrate.lean`, `Strata/Framework/Twist.lean`,
  `Strata/Alphabets/Slots.lean`,
  `Strata/Instances/PbO/`.
- Related: [ADR-0016](0016-one-group-three-homomorphisms.md),
  [ADR-0015](0015-columnar-spec-general-site-group.md).
