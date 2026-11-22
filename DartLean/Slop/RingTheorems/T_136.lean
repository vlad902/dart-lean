module

public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_50.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000136`: "ring is continuous on the left or right ===> ring is semiregular".

`P_92` (continuous) is a plain `RingProperty`, so the hypothesis is `P_92.left R` per this repo's
left-handed convention; `P_50` (semiregular) is a `SymmetricRingProperty`, so the conclusion needs
no suffix and DART's "on the left **or** right" is covered in full directly, via
`SymmetricRingProperty.of_left_or_right_imp`.

This is **Utumi's theorem** (Y. Utumi, *On continuous rings and self-injective rings*, Trans.
Amer. Math. Soc. 118 (1965), 158–173; Mohamed–Müller, *Continuous and Discrete Modules*, CUP
1990, Theorem 3.11).  The mathematics lives in `DartLean/Slop/CSContinuous/Continuous.lean`
(`isSemiregularRing_of_isCSRing_of_isC2`: continuity gives Nicholson's elementwise criterion
"for every `a` there is an idempotent `e ∈ R a` with `a * (1 - e) ∈ J(R)`") and in
`DartLean/Slop/Regular/Semiregular.lean` (`p50_of_isSemiregularRing`: that criterion gives both halves
of `P_50`). -/
@[dart_ring_theorem]
theorem T_136 : P_92.left R ∨ P_92.right R → P_50 R := by
  refine SymmetricRingProperty.of_left_or_right_imp (fun R _ ↦ ?_)
  exact fun h => p50_of_isSemiregularRing (isSemiregularRing_of_isCSRing_of_isC2 h.1 h.2)

end DartLean
