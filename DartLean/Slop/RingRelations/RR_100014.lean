module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_2.Def
public import DartLean.Slop.Rings.R_69.Def

@[expose] public section

namespace DartLean

/-- `RING_000002` (`ℚ`) `LOCALIZATION_OF` `RING_000069` (`ℤ_(2)`), the fraction field
`ℚ = Frac ℤ_(2)`. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100014 : LocalizationOf R_2 R_69 := by
  let f : R_69 →+* ℚ := IsLocalization.lift (M := m_69.primeCompl) (S := R_69)
    (g := Int.castRingHom ℚ) (fun y => by
      refine isUnit_iff_ne_zero.mpr ?_
      have hy : y.val ≠ 0 := fun h => y.property (by rw [h]; exact Ideal.zero_mem _)
      exact Int.cast_ne_zero.mpr hy)
  let _ : Algebra R_69 ℚ := f.toAlgebra
  have : @IsScalarTower ℤ R_69 ℚ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun a => by simp [f, RingHom.algebraMap_toAlgebra]
  have : IsFractionRing R_69 ℚ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m_69.primeCompl R_69 ℚ
  exact ⟨nonZeroDivisors R_69,
    ⟨(IsLocalization.algEquiv (nonZeroDivisors R_69) (Localization (nonZeroDivisors R_69))
      ℚ).symm.toRingEquiv⟩⟩

end DartLean
