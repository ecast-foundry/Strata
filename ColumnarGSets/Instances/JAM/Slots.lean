module

public import ColumnarGSets.Alphabets.Slots
public import ColumnarGSets.Instances.JAM.Spec
public meta import ColumnarGSets.Alphabets.Slots
public meta import ColumnarGSets.Instances.JAM.Spec

/-!
# The JAM alphabet is derived from a slot model

The extended JAM token alphabet (paper `def:extended`) is the configuration
space of the slot model with three slots per site,

- `up` (`+`, above the plane), `mid` (`0`, in the plane), `down` (`−`, below),
- where `mid` excludes `up` and `down` (an atom in the plane leaves no room
  above or below), while `up` and `down` are compatible (a buckled pair),
- and `K = ℤ/2` acts trivially (planar options) or by `up ↔ down`
  (buckled options: the vertical reflection).

| occupied slots | token |
|---|---|
| none | `zero` |
| `up` | `pos a` (`+a`) |
| `down` | `neg a` (`−a`) |
| `mid` | `fixed a` (`*a`) |
| `up`, `down` | `pair a b` (`(+a−b)`, Janus if `a ≠ b`) |

`tokenEquiv` is a bijection, and it turns the JAM action on tokens
(`Token.sign` for buckled options) into the action on slots. So the five
token kinds and the sign involution are not choices: they are forced by
the slot model (Theorem A of the theory of alphabets, for JAM).

## Main definitions

- `JamSlot`: the three slots; `jamSlots o`: the slot model of option type `o`.
- `tokenEquiv : Token Atom ≃ (jamSlots o).Config Atom`.

## Main results

- **`tokenEquiv_smul`**: `tokenEquiv (atomAct Atom o h t) = h • tokenEquiv t`.
- `card_config_fin2`: `1 + 3m + m² = 11` configurations for `m = 2`.

## References

- Paper §6, `def:extended`; §3, `rem:buckled`.
- Local notes `teoria-alfabetos.md` (Theorem A).
-/

@[expose] public section

namespace ColumnarGSets.Instances.JAM

open ColumnarGSets ColumnarGSets.Framework ColumnarGSets.Alphabets

/-- The three vertical slots of a JAM site. -/
inductive JamSlot where
  | up
  | mid
  | down
  deriving DecidableEq, Repr

instance : Fintype JamSlot :=
  ⟨{.up, .mid, .down}, fun s => by cases s <;> simp⟩

/-- `up` and `down` may be occupied together; `mid` excludes both. -/
def jamCompatible : JamSlot → JamSlot → Prop
  | .up, .down => True
  | .down, .up => True
  | _, _ => False

instance : DecidableRel jamCompatible := fun s t => by
  cases s <;> cases t <;> simp only [jamCompatible] <;> infer_instance

/-- The vertical reflection: `up ↔ down`, `mid` fixed. -/
def slotFlip : Equiv.Perm JamSlot := Equiv.swap .up .down

lemma slotFlip_mul_self : slotFlip * slotFlip = 1 := Equiv.swap_mul_self _ _

/-- The action of `K = ℤ/2` on the slots: trivial for planar options, the
vertical reflection for buckled ones. -/
def slotAct : OptionType → Multiplicative (ZMod 2) →* Equiv.Perm JamSlot
  | .planar => 1
  | .buckled => involutionHom slotFlip slotFlip_mul_self

lemma jamCompatible_iff (o : OptionType) (h : Multiplicative (ZMod 2)) (s t : JamSlot) :
    jamCompatible (slotAct o h s) (slotAct o h t) ↔ jamCompatible s t := by
  rcases Z2.eq_one_or_eq_v h with rfl | rfl
  · rw [map_one]; rfl
  · cases o
    · rfl
    · simp only [slotAct, involutionHom_v, slotFlip]
      cases s <;> cases t <;> simp [jamCompatible, Equiv.swap_apply_of_ne_of_ne]

/-- **The JAM slot model** of option type `o`. -/
def jamSlots (o : OptionType) : SlotModel where
  Slot := JamSlot
  K := Multiplicative (ZMod 2)
  compatible := jamCompatible
  slotAct := slotAct o
  compatible_iff := jamCompatible_iff o

variable {Atom : Type} {o : OptionType}

instance : DecidableRel (jamSlots o).compatible := inferInstanceAs (DecidableRel jamCompatible)
instance : Fintype (jamSlots o).Slot := inferInstanceAs (Fintype JamSlot)
instance : DecidableEq (jamSlots o).Slot := inferInstanceAs (DecidableEq JamSlot)

/-- The local configuration of a token. -/
def tokenToFun : Token Atom → JamSlot → Option Atom
  | .zero, _ => none
  | .pos a, .up => some a
  | .neg a, .down => some a
  | .fixed a, .mid => some a
  | .pair a _, .up => some a
  | .pair _ b, .down => some b
  | _, _ => none

lemma tokenToFun_admissible (t : Token Atom) :
    (jamSlots o).Admissible Atom (tokenToFun t) := by
  intro s u hsu hs hu
  cases t <;> cases s <;> cases u <;>
    simp_all [tokenToFun, jamSlots, jamCompatible]

/-- The token of a local configuration (the impossible patterns, where
`mid` is occupied together with `up` or `down`, never occur). -/
def funToToken (c : JamSlot → Option Atom) : Token Atom :=
  match c .up, c .mid, c .down with
  | none, none, none => .zero
  | some a, none, none => .pos a
  | none, none, some a => .neg a
  | none, some a, none => .fixed a
  | some a, none, some b => .pair a b
  | _, _, _ => .zero

/-- **The extended JAM alphabet is the configuration space of the slot
model** `{+, 0, −}` with `0` excluding `±`. -/
def tokenEquiv : Token Atom ≃ (jamSlots o).Config Atom where
  toFun t := ⟨tokenToFun t, tokenToFun_admissible t⟩
  invFun c := funToToken c.1
  left_inv t := by cases t <;> rfl
  right_inv := by
    rintro ⟨c, hc⟩
    have hum : c .up = none ∨ c .mid = none := by
      by_contra h
      rw [not_or] at h
      exact hc .up .mid (by intro e; cases e) (Option.isSome_iff_ne_none.2 h.1)
        (Option.isSome_iff_ne_none.2 h.2)
    have hdm : c .down = none ∨ c .mid = none := by
      by_contra h
      rw [not_or] at h
      exact hc .down .mid (by intro e; cases e) (Option.isSome_iff_ne_none.2 h.1)
        (Option.isSome_iff_ne_none.2 h.2)
    apply Subtype.ext
    funext s
    show tokenToFun (funToToken c) s = c s
    unfold funToToken
    cases hu : c .up <;> cases hm : c .mid <;> cases hd : c .down <;>
      simp only [hu, hm, hd] at hum hdm ⊢ <;>
      cases s <;> simp_all [tokenToFun]

/-- **The JAM action on tokens is the action on slots**: for buckled
options `Token.sign` is the vertical reflection `up ↔ down` of the slots;
for planar options both actions are trivial. -/
theorem tokenEquiv_smul (h : Multiplicative (ZMod 2)) (t : Token Atom) :
    (tokenEquiv (o := o) (atomAct Atom o h t)) =
      (show (jamSlots o).K from h) • (tokenEquiv (o := o) t) := by
  apply SlotModel.Config.ext
  intro s
  rw [SlotModel.smul_apply]
  rcases Z2.eq_one_or_eq_v h with rfl | rfl
  · erw [atomAct_one_apply, map_one]
    rfl
  · erw [atomAct_v_apply]
    cases o
    · rfl
    · show tokenToFun t.sign s = tokenToFun t ((involutionHom slotFlip slotFlip_mul_self Z2.v)⁻¹ s)
      rw [involutionHom_v]
      cases t <;> cases s <;> rfl

/-- With `m` atom species there are `1 + 3m + m²` local configurations,
as many as tokens: e.g. `11` for two species. -/
theorem card_config_fin2 : Fintype.card ((jamSlots .buckled).Config (Fin 2)) = 11 := by
  native_decide

end ColumnarGSets.Instances.JAM
