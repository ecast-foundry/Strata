# ADR 0016: `ColumnarSpec` with one group `G` and three homomorphisms; the product case becomes `ProductSpec`

## Status
Accepted (2026-12-01). Phases 1–3 implemented (2026-12-02); phase 4 in
ADR-0017; phase 5 implemented (2026-12-02).

## Context

Since ADR-0015, a columnar spec has two groups: a site group `P`, acting
on the `r` sites, and a layer group `K`, acting on the layers and on the
atoms. The symmetry group is the direct product `G = P × K`, and `K` never
moves the sites.

Some layered materials fall outside that model. In FeSe/PbO-type layers
(layer group P4/nmm: Fe on 2a, Se on 2c, above and below the Fe plane in a
checkerboard) the operation that turns a layer upside down is not the
mirror `z ↦ −z` alone. It is the `n`-glide perpendicular to `c` (the
mirror followed by the translation `(½, ½)`), or the inversion, or the
rotoreflection `-4`, and each of them **permutes the sites**: the Se above
the plane at one site goes to the Se below it at another.

The obstruction is the action, not the abstract group. The point group
4/mmm is abstractly `D₄ × ℤ/2`, but its `ℤ/2` factor (the inversion) acts
on the sites, which `ColumnarSpec` forbids for `K`.

None of the general results needs the product, except two:

- the Canonical Form Theorem, the Burnside sum by cycles of the layers
  (`burnside_cycles` uses only the layer action of `g`), the canonical
  filter, orbit transport, and the theory of alphabets (marks,
  equivalence, row orbits, minimal alphabets) hold for any group acting
  on the chains by the formula below;
- the **Product Theorem** (`κ = min_{t ∈ K} κ_P (t • a)`) and the
  **Column Theorem** (`P = S_r`) use the splitting `G = P × K`.

The periodic stacks of `Test/` already show the strain: `stackSpec` puts
its whole group in `K` and uses `P = Equiv.Perm (Fin 1)`, a trivial group,
only to fill the field.

### Alternatives considered

1. **Let `K` also act on the sites** (a fourth field
   `K →* Perm (Fin r)`). Rejected: the actions of `P` and `K` on the sites
   must then commute for `P × K` to act, which fails for the
   rotoreflection `-4` against the in-plane rotations; and it keeps a
   product the physics does not have.
2. **A semidirect product `P ⋊ K`.** Rejected as the primary interface:
   the extension need not split, and the choice of complement is not
   canonical. A semidirect product is still one group `G`, so it is a
   special case of the decision below.
3. **A site-dependent action on the atoms** (`G` acting on `A ≀ S_r`: a
   permutation of the sites together with one permutation of `A` per
   site). Not needed by any known material (in FeSe the flip swaps above
   and below for every Se alike); the most general form, left open until
   a material needs it.
4. **One group with three homomorphisms.** Accepted.

## Decision

### 1. The general spec takes the name of the theory

`Strata/Framework/Spec.lean`, namespace `Strata.Framework`:

```lean
structure ColumnarSpec where
  A : Type
  r : ℕ
  G : Type
  [instGroup : Group G]
  siteAct  : G →* Equiv.Perm (Fin r)
  atomAct  : G →* Equiv.Perm A
  layerAct : (k : ℕ) → G →* Equiv.Perm (Fin k)
```

acting on chains by

  `(g • c) i j = atomAct g (c ((layerAct k g)⁻¹ i) ((siteAct g)⁻¹ j))`,

with rows, row systems (`RowSystem S := SubMulAction S.G S.Row`),
`RowSystem.generated`, `RowSystem.chains`, and the row and column views
of the action, exactly as before with `g` in place of `(g.1, g.2)`.

The name `ColumnarSpec` goes to the general structure because it is the
object of the theory of columnar `G`-sets: one group `G`, not a pair.

### 2. The product case is `ProductSpec`

`Strata/Framework/ProductSpec.lean`: the former `ColumnarSpec`, renamed,
with the same fields (`P`, `K`, `colAct`, `atomAct`, `layerAct`) and API
(`FullySymmetric`, `symmetric`, `smul_comm_factors`, `column_smul_P`, …),
plus

```lean
def ProductSpec.toSpec (S : ProductSpec) : ColumnarSpec where
  G := S.P × S.K
  siteAct := S.colAct.comp (MonoidHom.fst _ _)
  atomAct := S.atomAct.comp (MonoidHom.snd _ _)
  layerAct k := (S.layerAct k).comp (MonoidHom.snd _ _)
```

`ProductSpec.Chain S k` and `ProductSpec.Row S` are defined as
`S.toSpec.Chain k` and `S.toSpec.Row`, and the action of `S.P × S.K` on
them is the general one (`inferInstanceAs`). Hence every general result
applies to a product spec by definitional unfolding, and the product
statements stay as they are. The rename is mechanical (about 100
occurrences in 24 files).

### 3. Where the product results go

| Result | General form |
|---|---|
| Canonical Form Theorem, Filter, OrbitCount | unchanged, stated for `S.G` |
| Burnside by cycles (`FixedPoints`) | `layerAct k g.2` becomes `layerAct k g` |
| Alphabets (marks, equivalence, row orbits, minimal alphabets) | `S.P × S.K` becomes `S.G` |
| Product Theorem | for any subgroup `N ≤ G` and a set `T` of representatives of the cosets `N t`: `κ a = min_{t ∈ T} κ_N (t • a)`. The usual choice is `N = ker layerAct` (the in-plane symmetries); `P` becomes a choice, not a datum. |
| Column Theorem | hypothesis: `N` fixes the layers and the atoms, and its image in `Perm (Fin r)` is all of `S_r`; for a product spec, `N = P × 1`. |
| `FlipSpec` | one group `G` with `ε : G →* ℤ/2` (does `g` turn the stack over?); layers act through `ε`; `card_fixed_flip` keeps its form (`aⁿ` or `b^(n/2) · a^(n%2)`). FeSe is a flip spec of this kind. Implemented as a predicate on a columnar spec, `ColumnarSpec.IsFlip ε`, rather than a new structure. |

### 4. Phases

1. The general `ColumnarSpec`, the rename to `ProductSpec`, and the
   bridge `ProductSpec.toSpec`. Acceptance: everything builds with no
   change to the statements in `Instances/` and `Test/`, and
   `Audit/Axioms.lean` is unchanged.
2. Port the generic results to the general spec; the product names
   remain as corollaries.
3. Product and Column Theorems with a subgroup `N`; the general
   `FlipSpec` with `ε`.
4. The FeSe instance (the choice of sites and alphabet is pending a
   crystallographic source for the layer group).
5. Optional: move the periodic stacks of `Test/` to the general spec,
   dropping the trivial `P`.

## Consequences

### Positive
- Layers whose flip permutes the sites (FeSe/PbO type) become
  expressible; the product case stays as it is.
- The name of the main structure matches the theory.
- The periodic stacks lose their dummy site group (phase 5).

### Negative
- A rename across the library, and one more indirection
  (`ProductSpec.toSpec`) between the product statements and the general
  ones; some `show`/`change` noise is expected where the two meet.

### Neutral
- ADR-0015 stays accepted: its site group `P` is now the first factor of
  a `ProductSpec`, and its stratification by hypothesis on `P` applies to
  the subgroup `N` of §3.

## References

- `Strata/Framework/Spec.lean`, `Strata/Framework/ProductSpec.lean`.
- `notes/teoria-alfabetos.md` (local), FeSe/PbO motivation.
- Related: [ADR-0015](0015-columnar-spec-general-site-group.md).

## Lessons from the implementation

- Instances stated for `ColumnarSpec` (keyed on `S.G`) do not fire for a
  `ProductSpec`: `toSpec` is reducible, so the query is about
  `S.P × S.K`. `ProductSpec.lean` restates the `MulAction` instances and
  `decidableMemGenerated`, passing the general instance explicitly.
- A `rw` with a general lemma does not see `S.toSpec.layerAct k g` as
  `S.layerAct k g.2`: rewrite with `ProductSpec.toSpec_layerAct` (and
  `toSpec_siteAct`, `toSpec_atomAct`), or close with `exact`, which
  unifies up to definitional unfolding. Where many product proofs rewrite
  with the same general lemma (the Burnside lemmas of
  `Framework/FixedPoints.lean`), a product-phrased copy in namespace
  `ProductSpec`, proved by the general one, is simpler than patching each
  proof.
- An argument of type `(jamSpec …).A` does not determine the general spec
  `?S` with `?S.A` in the lemma: pass the row system explicitly instead of
  `_` (`Instances/JAM/Minimal.lean`).
