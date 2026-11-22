module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_6.Def
public import DartLean.Slop.Rings.R_193.DimensionAux

@[expose] public section

namespace DartLean

/-- `ℤ[X] → Int(ℤ)`, the coefficientwise cast, corestricted to the subring `R_193`. -/
noncomputable def intPolyToR_193 : R_6 →+* R_193 :=
  RingHom.codRestrict (Polynomial.mapRingHom (Int.castRingHom ℚ)) R_193 DartLean.R_193.intPoly_map_mem

theorem intPolyToR_193_injective : Function.Injective intPolyToR_193 := by
  intro p q h
  have h' : p.map (Int.castRingHom ℚ) = q.map (Int.castRingHom ℚ) := congrArg Subtype.val h
  exact Polynomial.map_injective _ Int.cast_injective h'

/-- `RINGRELATION_000174`: `RING_000006` (`ℤ[x]`) `SUBRING_OF` `RING_000193` (`Int(ℤ)`, the
integer-valued polynomials). -/
@[dart_ring_rel]
theorem RR_174 : SubringOf R_6 R_193 :=
  ⟨intPolyToR_193, intPolyToR_193_injective⟩

end DartLean
