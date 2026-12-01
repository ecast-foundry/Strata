module

public import ColumnarGSets.Instances.JAM.ChainMarks
public meta import ColumnarGSets.Instances.JAM.Extended

/-!
# Isomorphisms between JAM options

The tables of marks (`Instances/JAM/ChainMarks.lean`) single out four
distinct `G`-sets among the eight options, and for options that share a
spec (alphabet and action) the isomorphism holds already at the level of
rows: the rows of each option form one orbit, and two orbits with the same
stabilizer are isomorphic (`orbitEquiv`). By Theorem D (row level ⇒ chain
level), the chain sets are then isomorphic for **every** number of layers:

- option 5 (1H) ≅ BPL: base rows `[+0, *j, (+k−k)]`, `[+0, +j, +k]`,
  stabilizer `{e, v}`;
- option 6 (1T) ≅ BU: base rows `[*j, +k, −k]`, `[+0, +j, −j]`,
  stabilizer `{e, (2 3)v}`;
- option 7 (Janus 1H) ≅ option 8 (Janus 1T): base rows
  `[+0, *j, (+k−l)]`, `[*j, +k, −l]`, trivial stabilizer.

So, up to `G`-isomorphism, the eight canonical options are four
configuration spaces: PL; BPL ≅ 5; BU ≅ 6; BBU ≅ 7 ≅ 8 (the last one,
across different alphabets, in `Instances/JAM/SubgroupClassification.lean`
via Lemma 4.5). Their USCI-CF monomials coincide accordingly. BPL and
BU are moreover isomorphic for even `n` only (Proposition 5.10).

## Main results

- `opt5_equiv_BPL`, `opt6_equiv_BU`, `opt7_equiv_opt8`.

## References

- Paper `tab:options`, `tab:option-summary`, `rem:option-5`, Prop. 5.10.
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets MulAction

theorem stab_opt5_BPL : ∀ g : Gs (Fin 2) .planar,
    g • jamRow (Fin 2) .planar (mkRow .zero (.fixed 0) (.pair 1 1)) =
        jamRow _ _ (mkRow .zero (.fixed 0) (.pair 1 1)) ↔
      g • jamRow (Fin 2) .planar (mkRow .zero (.pos 0) (.pos 1)) =
        jamRow _ _ (mkRow .zero (.pos 0) (.pos 1)) := by
  decide +kernel

theorem stab_opt6_BU : ∀ g : Gs (Fin 2) .buckled,
    g • jamRow (Fin 2) .buckled (mkRow (.fixed 0) (.pos 1) (.neg 1)) =
        jamRow _ _ (mkRow (.fixed 0) (.pos 1) (.neg 1)) ↔
      g • jamRow (Fin 2) .buckled (mkRow .zero (.pos 0) (.neg 0)) =
        jamRow _ _ (mkRow .zero (.pos 0) (.neg 0)) := by
  decide +kernel

theorem stab_opt7_opt8 : ∀ g : Gs (Fin 3) .buckled,
    g • jamRow (Fin 3) .buckled (mkRow .zero (.fixed 0) (.pair 1 2)) =
        jamRow _ _ (mkRow .zero (.fixed 0) (.pair 1 2)) ↔
      g • jamRow (Fin 3) .buckled (mkRow (.fixed 0) (.pos 1) (.neg 2)) =
        jamRow _ _ (mkRow (.fixed 0) (.pos 1) (.neg 2)) := by
  decide +kernel

/-- **Option 5 (1H) and BPL are isomorphic `G`-sets for every `n`.** -/
theorem opt5_equiv_BPL (n : ℕ) :
    ∃ E : opt5Rows.chains n ≃ bplRows.chains n, IsEquivariant (G := Gs (Fin 2) .planar) E :=
  chainsEquiv_of_stabilizer_eq _ _ (by ext g; exact stab_opt5_BPL g) n

/-- **Option 6 (1T) and BU are isomorphic `G`-sets for every `n`.** -/
theorem opt6_equiv_BU (n : ℕ) :
    ∃ E : opt6Rows.chains n ≃ buRows.chains n, IsEquivariant (G := Gs (Fin 2) .buckled) E :=
  chainsEquiv_of_stabilizer_eq _ _ (by ext g; exact stab_opt6_BU g) n

/-- **Options 7 (Janus 1H) and 8 (Janus 1T) are isomorphic `G`-sets for
every `n`.** -/
theorem opt7_equiv_opt8 (n : ℕ) :
    ∃ E : opt7Rows.chains n ≃ opt8Rows.chains n, IsEquivariant (G := Gs (Fin 3) .buckled) E :=
  chainsEquiv_of_stabilizer_eq _ _ (by ext g; exact stab_opt7_opt8 g) n

end ColumnarGSets.Instances.JAM
