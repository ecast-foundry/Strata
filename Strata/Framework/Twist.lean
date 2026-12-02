module

public import Strata.Framework.Spec
public import Strata.Framework.OrbitCount

/-!
# Twist: row systems isomorphic up to an automorphism of the group

Two row systems `R`, `R'`, each one orbit (of `b`, `b'`), can be
different `G`-sets (non-conjugate stabilizers) and still have the same
number of orbits of valid chains for every number of layers: it suffices
that an isomorphism `α` between their groups (an automorphism when the
spec is the same; the specs may differ, e.g. in their alphabets), which
keeps the action on the layers, carries the stabilizer of `b` onto that
of `b'`. Then
`g • b ↦ α g • b'` is a bijection `R → R'` with `f (g • w) = α g • f w`,
it extends row by row to the valid chains, and orbits are transported
along `α` (`card_orbits_twist`).

## Main definitions

- `twistRow`, `twistChain`: the bijections on valid rows and chains.

## Main results

- `twistRow_smul`, `twistChain_smul`: `f (g • x) = α g • f x`.
- **`card_orbits_twist`**: the same number of orbits for every `n`.

## References

- [ADR-0017](../../docs/adr/0017-scaffold-group-restriction-slots.md).
-/

@[expose] public section

namespace Strata.Framework

namespace ColumnarSpec

variable {S S' : ColumnarSpec} (α : S.G ≃* S'.G) {R : RowSystem S} {R' : RowSystem S'}
  {b : S.Row} {b' : S'.Row}
  (hR : ∀ w, w ∈ R ↔ ∃ g : S.G, g • b = w) (hR' : ∀ w, w ∈ R' ↔ ∃ g : S'.G, g • b' = w)
  (hstab : ∀ g : S.G, g • b = b ↔ α g • b' = b')

/-- **The twisted bijection on valid rows**: `g • b ↦ α g • b'`. -/
noncomputable def twistRow (w : R) : R' :=
  ⟨α (Classical.choose ((hR w.1).1 w.2)) • b', (hR' _).2 ⟨_, rfl⟩⟩

include hstab in
lemma twistRow_eq (w : R) (g : S.G) (hg : g • b = w.1) :
    (twistRow α hR hR' w).1 = α g • b' := by
  have hc := Classical.choose_spec ((hR w.1).1 w.2)
  have h1 : (g⁻¹ * Classical.choose ((hR w.1).1 w.2)) • b = b := by
    rw [mul_smul, hc, ← hg, inv_smul_smul]
  have h2 := (hstab _).1 h1
  rw [map_mul, map_inv, mul_smul] at h2
  exact inv_smul_eq_iff.1 h2

include hstab in
lemma twistRow_smul (x : S.G) (w : R) :
    (twistRow α hR hR' ⟨x • w.1, R.smul_mem x w.2⟩).1 = α x • (twistRow α hR hR' w).1 := by
  obtain ⟨g, hg⟩ := (hR w.1).1 w.2
  rw [twistRow_eq α hR hR' hstab _ (x * g) (by rw [mul_smul, hg]),
    twistRow_eq α hR hR' hstab w g hg, map_mul, mul_smul]

include hstab in
lemma twistRow_bijective : Function.Bijective (twistRow α hR hR') := by
  refine ⟨fun w w' h => ?_, fun w' => ?_⟩
  · obtain ⟨g, hg⟩ := (hR w.1).1 w.2
    obtain ⟨g', hg'⟩ := (hR w'.1).1 w'.2
    have h' := congrArg Subtype.val h
    rw [twistRow_eq α hR hR' hstab w g hg, twistRow_eq α hR hR' hstab w' g' hg'] at h'
    have h3 : α (g'⁻¹ * g) • b' = b' := by
      rw [map_mul, map_inv, mul_smul, h', inv_smul_smul]
    have h4 := (hstab _).2 h3
    rw [mul_smul, inv_smul_eq_iff, hg, hg'] at h4
    exact Subtype.ext h4
  · obtain ⟨h, hh⟩ := (hR' w'.1).1 w'.2
    refine ⟨⟨α.symm h • b, (hR _).2 ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
    rw [twistRow_eq α hR hR' hstab _ (α.symm h) rfl, MulEquiv.apply_symm_apply, hh]

/-- **The twisted bijection on valid chains**, row by row. -/
noncomputable def twistChain {k : ℕ} (c : R.chains k) : R'.chains k :=
  ⟨Chain.mk (S := S') fun i => (twistRow α hR hR' ⟨c.1.row i, c.2 i⟩).1,
    fun i => (twistRow α hR hR' ⟨c.1.row i, c.2 i⟩).2⟩

variable (hlayer : ∀ k (g : S.G), S'.layerAct k (α g) = S.layerAct k g)
include hstab hlayer

lemma twistChain_smul {k : ℕ} (x : S.G) (c : R.chains k) :
    twistChain α hR hR' (x • c) = α x • twistChain α hR hR' c := by
  refine Subtype.ext (Chain.ext fun i j => congrFun ?_ j)
  show (twistRow α hR hR' ⟨x • c.1.row ((S.layerAct k x)⁻¹ i), _⟩).1 =
    α x • (twistChain α hR hR' c).1.row ((S'.layerAct k (α x))⁻¹ i)
  rw [hlayer, twistRow_smul α hR hR' hstab x ⟨c.1.row _, c.2 _⟩]
  rfl

omit hlayer in
lemma twistChain_bijective (k : ℕ) : Function.Bijective (twistChain α hR hR' (k := k)) := by
  have hb := twistRow_bijective α hR hR' hstab
  refine ⟨fun c d h => Subtype.ext (Chain.ext fun i j => ?_), fun c' => ?_⟩
  · have h1 := congrArg (fun x => (x.1 : S'.Chain k).row i) h
    have h2 := hb.1 (Subtype.ext h1 : twistRow α hR hR' ⟨c.1.row i, c.2 i⟩ =
      twistRow α hR hR' ⟨d.1.row i, d.2 i⟩)
    exact congrFun (congrArg Subtype.val h2) j
  · choose w hw using fun i => hb.2 ⟨c'.1.row i, c'.2 i⟩
    refine ⟨⟨Chain.mk fun i => (w i).1, fun i => (w i).2⟩, Subtype.ext (Chain.ext fun i j => ?_)⟩
    exact congrFun (congrArg Subtype.val (hw i)) j

include hR hR' in
/-- **Isomorphic up to an automorphism, hence the same counts**: for every
number of layers, `R` and `R'` have the same number of orbits of valid
chains. -/
theorem card_orbits_twist (k : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel S.G (R.chains k))) =
      Nat.card (Quotient (MulAction.orbitRel S'.G (R'.chains k))) :=
  card_orbits_eq_of_surjective α.toMonoidHom α.surjective
    (Equiv.ofBijective _ (twistChain_bijective α hR hR' hstab k))
    (fun g c => twistChain_smul α hR hR' hstab hlayer g c)

end ColumnarSpec

end Strata.Framework
