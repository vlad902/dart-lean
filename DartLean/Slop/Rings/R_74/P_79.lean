module

public import DartLean.Slop.FPF.CentralNormFPF
public import DartLean.Slop.Rings.R_74.Euclidean
public import DartLean.Slop.Rings.R_74.P_163
public import DartLean.Slop.Framework.StarChirality

@[expose] public section

open Quaternion

namespace DartLean

/-- The Hurwitz order has central norms: `s · s̄ = N(s)` is a nonzero rational scalar. -/
theorem R_74_hasCentralNorm : CentralNormFPF.HasCentralNorm R_74 := by
  intro s hs
  set t : R_74 := ⟨star (s : Quaternion ℚ), isHurwitz_star s.property⟩
  have hcoe : ((s * t : R_74) : Quaternion ℚ) = ((normSq (s : Quaternion ℚ) : ℚ) : Quaternion ℚ) :=
    Quaternion.self_mul_star _
  refine ⟨t, ?_, ?_⟩
  · intro h
    refine hs (Subtype.ext ?_)
    have h0 : ((normSq (s : Quaternion ℚ) : ℚ) : Quaternion ℚ) = 0 := by rw [← hcoe, h]; rfl
    have h1 : normSq (s : Quaternion ℚ) = 0 := by
      have := congrArg QuaternionAlgebra.re h0
      simpa using this
    exact (normSq_eq_zero.mp h1)
  · rw [Semigroup.mem_center_iff]
    intro g
    refine Subtype.ext ?_
    change ((g * (s * t) : R_74) : Quaternion ℚ) = ((s * t * g : R_74) : Quaternion ℚ)
    rw [Subring.coe_mul _ g (s * t), Subring.coe_mul _ (s * t) g, hcoe]
    exact (Quaternion.coe_commutes _ _).symm

/-- **`RING_000074` (Hurwitz quaternions) is left finitely pseudo-Frobenius** (`PROP_000079`): a
left PID domain (`R_74_isPrincipalIdealRing`) in which every nonzero `s` has the nonzero central
multiple `s s̄ = N(s)` (`CentralNormFPF.P_79_left`). -/
@[dart_ring_property]
theorem P_79_left_R_74 : P_79.left R_74 :=
  CentralNormFPF.P_79_left R_74_hasCentralNorm

/-- The right-hand cell, through quaternion conjugation `R_74 ≅ R_74ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_79_right_R_74 : P_79.right R_74 :=
  RingProperty.right_of_starRing R_74.starRing P_79_left_R_74

end DartLean
