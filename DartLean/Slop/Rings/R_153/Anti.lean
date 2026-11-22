module

public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.Slop.Rings.R_153.P_163

@[expose] public section

namespace DartLean

namespace R_153

/-- `R_153 ≃+* R_153ᵐᵒᵖ`, from the involution `τ` of `P_163.lean`. -/
noncomputable def opRingEquiv : R_153 ≃+* R_153ᵐᵒᵖ :=
  letI := R_153.starRing
  starRingEquiv

/-- **Every `RingProperty` is left/right symmetric on `RING_000153`**, which is anti-automorphic
via `τ(∑ xⁿ aₙ) = ∑ xⁿ σⁿ(aₙ)`. -/
theorem left_iff_right {P : RingProperty} : P.left R_153 ↔ P.right R_153 :=
  RingProperty.left_iff_right_of_antiAutomorphic ⟨opRingEquiv⟩

end R_153

end DartLean
