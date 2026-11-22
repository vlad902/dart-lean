module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.Rings.R_4.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000036`: `RING_000033` (algebraic integers) `SUBRING_OF` `RING_000004` (ℂ). `R_33`
is by construction a `Subalgebra ℤ ℂ`. -/
@[dart_ring_rel]
theorem RR_36 : SubringOf R_33 R_4 :=
  ⟨(integralClosure ℤ ℂ).val.toRingHom, Subtype.val_injective⟩

end DartLean
