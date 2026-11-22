module

public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingProperties.P_128.Def
public import DartLean.Slop.RingProperties.P_146.Def

@[expose] public section

/-! # "Small radical" properties of semiprimitive rings

Every property whose content is "`J(R)` is small" (nilpotent `P_21`, nil `P_22`, T-nilpotent
`P_97`, `Nil(R) = J(R)` `P_128` for reduced commutative rings) or "idempotents lift modulo
`J(R)`" (`P_26`, the lift/rad half of `P_146`) holds trivially when `J(R) = 0`. -/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

theorem P_21_of_jacobson_eq_bot (h : Ring.jacobson R = ⊥) : P_21 R := by
  change IsNilpotent (Ring.jacobson R)
  rw [h]
  exact ⟨1, by simp⟩

theorem P_22_of_jacobson_eq_bot (h : Ring.jacobson R = ⊥) : P_22 R := by
  intro x hx
  rw [h, Submodule.mem_bot] at hx
  exact hx ▸ IsNilpotent.zero

theorem P_97_left_of_jacobson_eq_bot (h : Ring.jacobson R = ⊥) : P_97.left R := by
  intro f hf
  refine ⟨0, ?_⟩
  have := hf 0
  rw [h, Submodule.mem_bot] at this
  simp [this]

theorem P_128_of_jacobson_eq_bot {R : Type u} [CommRing R] [IsReduced R]
    (h : Ring.jacobson R = ⊥) : P_128 R := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, h, Submodule.mem_bot]
  exact ⟨fun hx => hx ▸ IsNilpotent.zero, IsNilpotent.eq_zero⟩

theorem P_26_of_jacobson_eq_bot (h : Ring.jacobson R = ⊥) : P_26 R := by
  intro e' he'
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e'
  refine ⟨x, ?_, rfl⟩
  have hx : x * x - x ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq, map_mul]
    exact he'
  rw [h, Submodule.mem_bot, sub_eq_zero] at hx
  exact hx

theorem liftRad_of_jacobson_eq_bot (h : Ring.jacobson R = ⊥) : P146.LiftRad R := by
  refine (P146.liftRad_iff R).mpr fun x hx => ⟨x, ?_, by simp⟩
  rw [h, Submodule.mem_bot, sub_eq_zero] at hx
  exact hx

theorem P_146_of_P_48_of_jacobson_eq_bot (h48 : P_48 R) (h : Ring.jacobson R = ⊥) :
    P_146 R :=
  ⟨h48, liftRad_of_jacobson_eq_bot h⟩

end DartLean
