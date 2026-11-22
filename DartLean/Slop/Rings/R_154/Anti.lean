module

public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.Slop.Rings.R_154.P_163

@[expose] public section

namespace DartLean

namespace R_154

/-! # `RING_000154` has no left/right asymmetry

DART's involution `(α, v) ↦ (ᾱ, v)` (`PROP_000163`, formalized in `P_163.lean`) is an
anti-automorphism, so `R_154 ≃+* R_154ᵐᵒᵖ` and every `RingProperty` holds on the left exactly
when it holds on the right.  DART itself records `PROP_000162` as true here, by
*"Logic (rings) 496: anti-automorphic ⟸ involutive"*. -/

/-- `R_154 ≃+* R_154ᵐᵒᵖ`, from the involution of `P_163`. -/
def opRingEquiv : R_154 ≃+* R_154ᵐᵒᵖ :=
  letI := R_154.starRing
  starRingEquiv

theorem antiAutomorphic : P_162 R_154 := ⟨opRingEquiv⟩

/-- **Every `RingProperty` is left/right symmetric on `RING_000154`.** -/
theorem left_iff_right {P : RingProperty} : P.left R_154 ↔ P.right R_154 :=
  RingProperty.left_iff_right_of_antiAutomorphic antiAutomorphic

end R_154

end DartLean
