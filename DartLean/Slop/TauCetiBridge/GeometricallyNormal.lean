module

public import DartLean.Slop.RingProperties.P_119.Def
public import TauCeti.RingTheory.Normal.GeometricallyNormal

@[expose] public section

/-! # Geometric normality implies normality

A geometrically normal algebra over a field is a normal ring (take the base extension `K = k`),
hence satisfies DART's `P_118`.
-/

namespace Algebra.IsGeometricallyNormal

/-- **A geometrically normal algebra is a normal ring.** -/
theorem isNormalRing {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.IsGeometricallyNormal k A] : DartLean.IsNormalRing A :=
  fun p _ ↦ Ideal.isDomain_and_isIntegrallyClosed_atPrime_of_isGeometricallyNormal (k := k) p

/-- **A geometrically normal algebra satisfies `P_118`.** -/
theorem isP118 {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.IsGeometricallyNormal k A] : DartLean.P_118 A :=
  (DartLean.isNormalRing_iff_P_118 A).mp (isNormalRing (k := k))

end Algebra.IsGeometricallyNormal
