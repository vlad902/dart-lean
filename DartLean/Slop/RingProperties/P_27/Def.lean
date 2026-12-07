module

public import DartLean.RingProperty
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Tactic.NoncommRing
public import TauCeti.RingTheory.StableRange

@[expose] public section

namespace DartLean

/-- The Bezout form of stable range one is TauCeti's `HasStableRangeLE · 1`.

The left-handed form `x * a + b = 1 → ∃ y, IsUnit (a + y * b)` is equivalent to TauCeti's
unimodular-pair form by passing to the opposite ring: `HasStableRangeLE` is invariant under
`R ↦ Rᵐᵒᵖ` (Vaserstein's second theorem, `TauCeti.hasStableRangeLE_mop_iff`), and the latter form
reads back as the left-handed one after unapping. -/
theorem isStableRange1_iff_hasStableRangeLE_one {R : Type*} [Ring R] :
    (∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)) ↔
      TauCeti.HasStableRangeLE R 1 := by
  constructor
  · intro h
    rw [← TauCeti.hasStableRangeLE_mop_iff]
    refine TauCeti.hasStableRangeLE_one_iff.mpr ?_
    intro A B X Y hXY
    have hXY' : X.unop * A.unop + Y.unop * B.unop = 1 := by
      have := congrArg MulOpposite.unop hXY
      simpa using this
    obtain ⟨c, hc⟩ := h A.unop (Y.unop * B.unop) X.unop hXY'
    exact ⟨MulOpposite.op (c * Y.unop), by simpa [mul_assoc] using hc.op⟩
  · intro h
    have hQ := TauCeti.hasStableRangeLE_one_iff.mp (TauCeti.hasStableRangeLE_mop_iff.mpr h)
    intro a b x hx
    have hrel : MulOpposite.op a * MulOpposite.op x + MulOpposite.op b * 1 = 1 := by
      rw [mul_one, ← MulOpposite.op_mul, ← MulOpposite.op_add, hx, MulOpposite.op_one]
    obtain ⟨C, hC⟩ := hQ (MulOpposite.op a) (MulOpposite.op b) (MulOpposite.op x) 1 hrel
    exact ⟨C.unop, by simpa using hC.unop⟩

/-- DART's `PROP_000027`, "stable range 1": if `x * a + b = 1` then there is a `y` such that
`a + y * b` is a unit.

We formalize DART's text literally. Note that this is a *one-sided* statement as written (the
coefficient `x` multiplies `a` on the left, and the correcting coefficient `y` multiplies `b` on
the left), so per this project's convention it is a plain `RingProperty` applied to `R` directly.

Stable range 1 is a classical left/right symmetric condition, matching DART's `symmetric = true`.
This is a genuine theorem of Vaserstein rather than a formal `Rᵐᵒᵖ` unfolding; the `symmetric`
field is discharged through `isStableRange1_iff_hasStableRangeLE_one` and TauCeti's invariance of
`HasStableRangeLE` under `R ↦ Rᵐᵒᵖ`. -/
@[dart_property]
def P_27 : SymmetricRingProperty where
  toPred R := ∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)
  well_defined {R S} _ _ φ h := by
    intro a b x hx
    have hx' : φ.symm x * φ.symm a + φ.symm b = 1 := by
      have := congrArg φ.symm hx
      simpa using this
    obtain ⟨y, hy⟩ := h (φ.symm a) (φ.symm b) (φ.symm x) hx'
    refine ⟨φ y, ?_⟩
    have := hy.map φ
    simpa using this
  symmetric {R} _ h :=
    isStableRange1_iff_hasStableRangeLE_one.mpr
      (TauCeti.hasStableRangeLE_mop_iff.mpr (isStableRange1_iff_hasStableRangeLE_one.mp h))

section

universe v w

private theorem P_27.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)) :
    ∀ a b x : S, x * a + b = 1 → ∃ y : S, IsUnit (a + y * b) := by
  intro a b x hx
  have hx' : φ.symm x * φ.symm a + φ.symm b = 1 := by
    have := congrArg φ.symm hx
    simpa using this
  obtain ⟨y, hy⟩ := h (φ.symm a) (φ.symm b) (φ.symm x) hx'
  refine ⟨φ y, ?_⟩
  have := hy.map φ
  simpa using this

/-- `P_27` ("stable range 1") is invariant under `ULift`. -/
theorem P_27.ulift_iff : RingPropertyULifts.{v, w} P_27 P_27 := fun {R : Type v} [Ring R] =>
  ⟨P_27.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_27.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
