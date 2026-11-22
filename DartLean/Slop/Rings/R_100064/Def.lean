module

public import DartLean.Slop.Rings.R_131.Def
public import DartLean.Slop.Framework.RingRelation
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

/-! # `R_100064`: the dual numbers `R_131[ε]` over Nagata's ring `R_131`

`R_100064 = R_131 ⋉ R_131 = R_131[ε]/(ε²)`, the trivial extension of `RING_000131` (Nagata's
Noetherian domain that is not N-1) by itself.  It maps onto `R_131` by `ε ↦ 0` (`imageOf`). -/

namespace DartLean

/-- `R_100064 = R_131[ε]`, the dual numbers over `R_131`. -/
abbrev R_100064 : Type := TrivSqZeroExt R_131 R_131

namespace R_100064

/-- `R_131` is a quotient of its dual numbers (`ε ↦ 0`). -/
theorem imageOf : ImageOf R_131 R_100064 :=
  ⟨(TrivSqZeroExt.fstHom R_131 R_131 R_131).toRingHom, fun r => ⟨TrivSqZeroExt.inl r, rfl⟩⟩

end R_100064

end DartLean
