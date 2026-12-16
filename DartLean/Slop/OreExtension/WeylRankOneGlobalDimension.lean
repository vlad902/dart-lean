module

public import DartLean.Slop.Dimension.GlobalDimensionOreChart
public import DartLean.Slop.OreExtension.WeylRankOneChart
public import DartLean.Slop.Rings.R_125.RoughGlobalDimension

@[expose] public section

/-! # The global dimension bound for the first Weyl algebra -/

namespace DartLean.WeylK

universe u

variable (K : Type u) [Field K] [CharZero K]

/-- Over a field of characteristic zero, the first Weyl algebra is left hereditary. -/
theorem globalDimension_A1_le_one : globalDimension.{u} (A1 K) ≤ 1 := by
  let : Algebra K (WeylPair.A1 K) := WeylPair.scalarAlgebra K K
  let : IsNoetherianRing (WeylPair.A1 K) := DiffPoly.isNoetherianRing (d := WeylPair.dy K)
  let e := WeylPair.fourier K
  let c := rankOneChart K
  have hRat : globalDimension.{u} (A1Rat K) ≤ 1 :=
    (globalDimension_le_one_iff _).mpr
      (P_70_left_of_P_65_left (DiffPoly.P_65_left (rationalDerivative K)))
  change globalDimension.{u} (WeylPair.A1 K) ≤ 1
  refine globalDimension_le_of_ore_charts 1 c (c.comp e)
    (globalDimension_A1_le_two K) hRat hRat (rankOneRightFractions K)
    (c.rightFractions_comp e (rankOneRightFractions K)) ?_
  intro M v s t hs ht
  have hrel : DiffPoly.X (WeylPair.dy K) * WeylPair.y K -
      WeylPair.y K * DiffPoly.X (WeylPair.dy K) = 1 :=
    sub_eq_iff_eq_add.mpr ((WeylPair.d_mul_y K).trans (add_comm _ _))
  refine weylPair_joint_detection (K := K) (WeylPair.y K) (DiffPoly.X (WeylPair.dy K))
    hrel e (WeylPair.fourier_y K) ?_ v s t hs ht
  ext a
  exact WeylPair.fourier_const K (algebraMap K K a)

end DartLean.WeylK
