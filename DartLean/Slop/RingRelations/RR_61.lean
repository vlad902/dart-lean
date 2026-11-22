module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_18.Def
public import DartLean.Slop.Rings.R_4.Def
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000061`: `RING_000018` (algebraic numbers) `SUBRING_OF` `RING_000004` (ℂ).
`AlgebraicClosure ℚ` is algebraic over `ℚ`, and `ℂ` is algebraically closed, so the universal
lift `IsAlgClosed.lift` embeds it into `ℂ`; the resulting field hom is automatically injective. -/
@[dart_ring_rel]
theorem RR_61 : SubringOf R_18 R_4 :=
  ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)).toRingHom, RingHom.injective _⟩

end DartLean
