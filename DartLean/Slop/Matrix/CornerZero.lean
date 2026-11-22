module

public import DartLean.RingMetaProperty

@[expose] public section

universe u v

namespace DartLean

/-! # The zero idempotent, and the generic `MP_7` refutation

`MP_7` (`METAPROP_000007`) asks whether `eRe` inherits a property from `R` for an **arbitrary**
idempotent `e` — unlike `MP_8`, which additionally assumes `e` is *full* (`ReR = R`).  Nothing in
`DartLean/RingMetaProperty.lean` excludes `e = 0`, and `0·R·0` is the **zero ring**
(`subsingleton_corner_zero`).

Consequently `MP_7` is **false for every property whose predicate forces `Nontrivial`** — every
domain-flavoured, field-flavoured or simplicity-flavoured property — as soon as *some* ring has
the property at all.  `not_MP_7_of_requires_nontrivial` packages this; it is the exact reason
`DartLean/Slop/Matrix/CornerMetaProperty.lean`'s "a full idempotent is `1`" shortcut has no `MP_7`
analogue (fullness is precisely what rules `e = 0` out).

Refuting `MP_7 P` needs a witness ring *in the same universe* `u` that `MP_7`/`P` are stated at,
so the witnesses are built as `ULift`s of concrete small rings.  The `ULift` instances missing
from Mathlib that this needs (`CharZero`, `IsStrictOrderedRing`, `Archimedean`) are supplied
below; `ULift.field`, `ULift.commRing` etc. are already in Mathlib.
-/

/-- `0` is an idempotent of every ring — the idempotent that `MP_7` allows and `MP_8` forbids. -/
theorem zero_isIdempotentElem {R : Type u} [Ring R] : IsIdempotentElem (0 : R) := by
  simp [IsIdempotentElem]

/-- **The corner at `e = 0` is the zero ring.**  `x ∈ 0·R·0` forces `x = 0 * x = 0`. -/
theorem subsingleton_corner_zero {R : Type u} [Ring R] :
    Subsingleton (zero_isIdempotentElem (R := R)).Corner := by
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  rw [Subsemigroup.mem_corner_iff zero_isIdempotentElem] at ha hb
  simp only [zero_mul, mul_zero] at ha hb
  exact Subtype.ext (ha.1.symm.trans hb.1)

/-- **Generic `MP_7` refutation.**  If `P` fails on the zero ring and *some* ring `S` in `Type u`
has `P`, then `MP_7 P` is false: apply it to `S` at the idempotent `e = 0`, whose corner is the
zero ring. -/
theorem not_MP_7_of_fails_on_subsingleton {P : RingProperty}
    (hfail : ∀ {R : Type u} [Ring R], Subsingleton R → ¬ P.toPred R)
    {S : Type u} [Ring S] (hS : P.toPred S) : ¬ MP_7 P := fun hmp =>
  hfail subsingleton_corner_zero (hmp (zero_isIdempotentElem (R := S)) hS)

/-- `not_MP_7_of_fails_on_subsingleton` in the common shape: `P`'s predicate forces
`Nontrivial`. -/
theorem not_MP_7_of_requires_nontrivial {P : RingProperty}
    (hnt : ∀ {R : Type u} [Ring R], P.toPred R → Nontrivial R)
    {S : Type u} [Ring S] (hS : P.toPred S) : ¬ MP_7 P :=
  not_MP_7_of_fails_on_subsingleton
    (fun hs h => (not_subsingleton_iff_nontrivial.2 (hnt h)) hs) hS

/-- `not_MP_7_of_requires_nontrivial` for a property that forces `IsField` — i.e. for everything
built with `SymmetricRingProperty.ofFieldProperty`. -/
theorem not_MP_7_of_isField {P : RingProperty}
    (hf : ∀ {R : Type u} [Ring R], P.toPred R → IsField R)
    {S : Type u} [Ring S] (hS : P.toPred S) : ¬ MP_7 P :=
  not_MP_7_of_requires_nontrivial (fun h => ⟨(hf h).exists_pair_ne⟩) hS

/-- `not_MP_7_of_requires_nontrivial` for a property that forces `IsDomain`. -/
theorem not_MP_7_of_isDomain {P : RingProperty}
    (hd : ∀ {R : Type u} [Ring R], P.toPred R → IsDomain R)
    {S : Type u} [Ring S] (hS : P.toPred S) : ¬ MP_7 P :=
  not_MP_7_of_requires_nontrivial (fun h => have := hd h; inferInstance) hS

/-- A subsingleton ring has only one two-sided ideal, so `⊥ = ⊤` there.  Used to refute the
properties that assert the *existence* of a nonzero ideal. -/
theorem subsingleton_twoSidedIdeal {R : Type u} [Ring R] (hs : Subsingleton R) :
    Subsingleton (TwoSidedIdeal R) :=
  ⟨fun I J => SetLike.ext fun x => by rw [Subsingleton.elim x 0]; simp⟩

/-! ### `ULift` instances for the witness rings

`MP_7` quantifies over `R : Type u`, so a refutation needs a witness in `Type u`; `ULift` supplies
one from any concrete small ring, but a few of the relevant classes have no `ULift` instance in
Mathlib. -/

section ULiftWitness

variable {α : Type v}

instance ULift.instCharZero [AddMonoidWithOne α] [CharZero α] : CharZero (ULift.{u} α) where
  cast_injective _ _ h := Nat.cast_injective (R := α) (congrArg ULift.down h)

instance ULift.instIsStrictOrderedRing [LinearOrder α] [Ring α] [IsStrictOrderedRing α] :
    IsStrictOrderedRing (ULift.{u} α) :=
  Function.Injective.isStrictOrderedRing (ULift.down) rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

instance ULift.instArchimedean [LinearOrder α] [Ring α] [IsStrictOrderedRing α] [Archimedean α] :
    Archimedean (ULift.{u} α) := by
  constructor
  intro x y hy
  obtain ⟨n, hn⟩ := Archimedean.arch x.down (show (0 : α) < y.down from hy)
  exact ⟨n, by change x.down ≤ (n • y).down; simpa using hn⟩

end ULiftWitness

end DartLean
