module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Slop.Rings.R_198.Def

@[expose] public section

namespace DartLean

/-- The composite `ℚ → ℝ → ℍ` (`ℝ`'s scalar quaternions), injective since both factors are ring
homs out of a division ring into a nontrivial ring. -/
noncomputable def ratToQuat : ℚ →+* Quaternion ℝ := (algebraMap ℝ (Quaternion ℝ)).comp (Rat.castHom ℝ)

theorem ratToQuat_injective : Function.Injective ratToQuat :=
  (algebraMap ℝ (Quaternion ℝ)).injective.comp (Rat.castHom ℝ).injective

/-- `RINGRELATION_000183`: `RING_000007` (`ℚ[x]`) `SUBRING_OF` `RING_000198` (`ℍ[x]`).
Coefficientwise along the (injective) ring hom `ℚ → ℍ`. -/
@[dart_ring_rel]
theorem RR_183 : SubringOf R_7 R_198 :=
  ⟨Polynomial.mapRingHom ratToQuat, Polynomial.map_injective _ ratToQuat_injective⟩

end DartLean
