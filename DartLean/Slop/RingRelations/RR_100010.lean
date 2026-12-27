module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.NCAdicCompletion.Primitive
public import DartLean.Slop.NCAdicCompletion.Engines

@[expose] public section

namespace DartLean

namespace RR_100010Aux

open R_119Krull in
/-- The kernel of `lhom : R_119 ↠ ℚ[t, t⁻¹]` is idempotent. -/
theorem ker_lhom_mul_self : RingHom.ker lhom.toRingHom * RingHom.ker lhom.toRingHom =
    RingHom.ker lhom.toRingHom := by
  refine le_antisymm Ideal.mul_le_right fun p hp ↦ ?_
  obtain ⟨n, hn⟩ := exists_mul_y_pow_x_pow_eq_zero (mem_FM_of_lhom_eq_zero (RingHom.mem_ker.mp hp))
  have hq : 1 - R_119.y ^ n * R_119.x ^ n ∈ RingHom.ker lhom.toRingHom := by
    rw [RingHom.mem_ker, map_sub, map_one]
    change 1 - lhom (R_119.y ^ n * R_119.x ^ n) = 0
    rw [lhom_y_pow_mul_x_pow, sub_self]
  have : p = p * (1 - R_119.y ^ n * R_119.x ^ n) := by
    rw [mul_sub, mul_one, hn, sub_zero]
  rw [this]
  exact Submodule.mul_mem_mul hp hq

end RR_100010Aux

open R_119Krull in
/-- `RING_000175` (`ℚ[t, t⁻¹]`) `COMPLETION_OF` `RING_000119` (Toeplitz–Jacobson algebra), at the
kernel of `lhom : R_119 ↠ ℚ[t, t⁻¹]` (the socle), which is idempotent, so the completion is the
quotient `ℚ[t, t⁻¹]`. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100010 : CompletionOf R_175 R_119 := by
  refine ⟨RingHom.ker lhom.toRingHom, inferInstance, RingHom.ker_ne_top _, ?_⟩
  have hq : (RingHom.ker lhom.toRingHom) ^ 1 • (⊤ : Ideal R_119) = RingHom.ker lhom.toRingHom := by
    rw [_root_.NCAdicCompletion.smul_top_eq_pow, Submodule.pow_one]
  exact ⟨(((_root_.NCAdicCompletion.equivQuotientOfPowStable (RingHom.ker lhom.toRingHom) 1
      (_root_.NCAdicCompletion.pow_eq_self_of_mul_self_eq _
        RR_100010Aux.ker_lhom_mul_self)).trans (Ideal.quotEquivOfEq hq)).trans
    (RingHom.quotientKerEquivOfSurjective lhom_surjective)).symm⟩

end DartLean
