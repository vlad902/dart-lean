module

public import DartLean.Slop.FPF.FPFRickartCSHelpers
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101067` — semiprime ∧ right FPF ∧ right co-Hopfian ⟹ von Neumann regular

**Citation.** W. D. Burgess, *On nonsingular right FPF rings*, Comm. Algebra 12 (14) (1984)
1729–1750, Theorem 1.3: for a semiprime right FPF ring `R` the classical left quotient ring exists
and equals `Q = Qʳ_max(R)`, which is von Neumann regular.  If every regular element of `R` is a
unit, then `R = Q^l_cl(R) = Q`.

**Proof** (left-handed engine `SemiprimeFPFCoHopf.P_14_of_regular_isUnit`, for a semiprime left
FPF ring `B` with `Q = Qˡ_max(B)`).

1. `B` is left nonsingular (`T_609`), so `Q` is von Neumann regular and `ofRing : B → Q` is
   injective.
2. Burgess 1.3 (mirrored, `FPFRickartCS.exists_unit_denom`): every `q ∈ Q` is `q = c t⁻¹` with
   `c, t ∈ B` and `t` a unit of `Q`.  Such a `t` is regular in `B` (both annihilators vanish in
   `Q`), so by hypothesis `t` is a unit of `B` and `q = ofRing (c t⁻¹)`.
3. Hence `ofRing` is a ring isomorphism `B ≃ Q`, and `B` is von Neumann regular.

Only "every regular element is a unit" is used, so either co-Hopfian side suffices; the
other-side variant T_101068 is `T_101068`, from the same engine.  Dropping semiprimeness is open.
-/

namespace SemiprimeFPFCoHopf

open MaxLeftQuotientRing

variable {B : Type u} [Ring B]

/-- **Engine** (left-handed): a semiprime left FPF ring in which every regular element is a unit
is von Neumann regular (indeed `B = Qˡ_max(B)`). -/
theorem P_14_of_regular_isUnit (h11 : P_11 B) (hfpf : P_79.{u}.left B)
    (hreg : ∀ t : B, (∀ y, y * t = 0 → y = 0) → (∀ y, t * y = 0 → y = 0) → IsUnit t) :
    P_14 B := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf h11
  have hinj : Function.Injective (ofRing : B →+* MaxLeftQuotientRing B) := ofRing_injective
  have hsurj : Function.Surjective (ofRing : B →+* MaxLeftQuotientRing B) := by
    intro q
    obtain ⟨t, v, hvt, htv, c, hc⟩ := FPFRickartCS.exists_unit_denom h11 hfpf q
    have ht : IsUnit t := by
      refine hreg t (fun y hy => (map_eq_zero_iff _ hinj).mp ?_)
        (fun y hy => (map_eq_zero_iff _ hinj).mp ?_)
      · calc ofRing y = ofRing (y * t) * v := by rw [map_mul, mul_assoc, htv, mul_one]
          _ = 0 := by rw [hy, map_zero, zero_mul]
      · calc ofRing y = v * ofRing (t * y) := by rw [map_mul, ← mul_assoc, hvt, one_mul]
          _ = 0 := by rw [hy, map_zero, mul_zero]
    obtain ⟨w, rfl⟩ := ht
    refine ⟨c * ↑w⁻¹, ?_⟩
    rw [map_mul, ← hc, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  exact P_14.well_defined (RingEquiv.ofBijective _ ⟨hinj, hsurj⟩).symm (isVonNeumannRegular hns)

end SemiprimeFPFCoHopf

variable {R : Type u} [Ring R]

/-- **T_101067** (`0:11 ∧ 3:79 ∧ 3:83 ⟹ 0:14`): a semiprime right FPF right co-Hopfian ring is
von Neumann regular. -/
@[dart_ring_theorem]
theorem T_101067 : P_11 R ∧ P_79.{u}.right R ∧ P_83.right R → P_14 R :=
  fun ⟨h11, h79, h83⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_14).2
    (SemiprimeFPFCoHopf.P_14_of_regular_isUnit (B := Rᵐᵒᵖ)
      ((SymmetricRingProperty.symmetric_iff' R P_11).1 h11) h79 fun t hl _ => h83 t hl)

/-- **T_101067, mirror** (`0:11 ∧ 2:79 ∧ 2:83 ⟹ 0:14`). -/
theorem T_101067_left : P_11 R ∧ P_79.{u}.left R ∧ P_83.left R → P_14 R :=
  fun ⟨h11, h79, h83⟩ =>
    SemiprimeFPFCoHopf.P_14_of_regular_isUnit h11 h79 fun t hl _ => h83 t hl

end DartLean
