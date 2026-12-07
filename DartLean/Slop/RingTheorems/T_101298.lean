module

public import DartLean.Slop.RingTheorems.T_101298.PeirceIdeal
public import DartLean.RingProperties.P_67.Def

@[expose] public section

namespace DartLean

open BezoutSemilocal MulOpposite

/-! # Two-sided Bézout semilocal rings are compressible -/

/-- **T_101298**. Two-sided Bézout and semilocal imply compressible. -/
@[dart_ring_theorem]
theorem T_101298 {R : Type*} [Ring R] :
    (P_67.left R ∧ P_67.right R) ∧ P_24 R → P_144 R := by
  rintro ⟨⟨hleft, hright⟩, h24⟩
  have : IsBezout R := hleft
  have : IsBezout Rᵐᵒᵖ := hright
  refine p144_of_lift h24 fun {e} he c hcen _ hc hec => ?_
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  obtain ⟨a, ha, haπ⟩ := exists_lift hc
  obtain ⟨l, hl, hla⟩ := exists_left_identity h24 he ha
  have heop : IsIdempotentElem (op e) := congrArg op he.eq
  obtain ⟨r, hr, har⟩ := exists_left_identity (P_24.symmetric h24) heop (op_mem_peirceIdeal ha)
  have hra : a * r.unop = a := congrArg unop har
  let h := r.unop + l - r.unop * l
  have hh : h ∈ peirceIdeal e :=
    sub_mem (add_mem (unop_mem_peirceIdeal hr) hl) (Ideal.mul_mem_left _ _ hl)
  have hha : h * a = a := by
    dsimp [h]
    rw [sub_mul, add_mul, mul_assoc, hla]
    abel
  have hah : a * h = a := by
    dsimp [h]
    rw [mul_sub, mul_add, ← mul_assoc, hra]
    abel
  have hhπ : π h = c := by
    have hfix := congrArg π hha
    rw [map_mul, haπ, map_mul_cover hh c hcen hec] at hfix
    exact hfix
  let b := a + 1 - h
  have hbπ : π b = 1 := by
    dsimp [b]
    rw [map_sub, map_add, map_one, haπ, hhπ]
    abel
  have hb : IsUnit b := by
    rw [← sub_sub_cancel 1 b]
    apply TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (1 - b) = 0
    rw [map_sub, map_one, hbπ, sub_self]
  obtain ⟨u, hu⟩ := hb
  have hua : (u : R) * a = a * a := by
    rw [hu]
    dsimp [b]
    rw [sub_mul, add_mul, one_mul, hha, add_sub_cancel_right]
  have hau : a * (u : R) = a * a := by
    rw [hu]
    dsimp [b]
    rw [mul_sub, mul_add, mul_one, hah, add_sub_cancel_right]
  have hcomm : Commute a (u : R) := hau.trans hua.symm
  have hda : (a * (↑u⁻¹ : R)) * a = a := by
    rw [hcomm.units_inv_right.eq, mul_assoc, ← hua, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨a * (↑u⁻¹ : R), ?_, ?_⟩
  · change _ * (a * (↑u⁻¹ : R)) = _
    rw [← mul_assoc, hda]
  · have hd : (a * (↑u⁻¹ : R)) * (u : R) = a := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    have hπd := congrArg π hd
    rw [map_mul, hu, hbπ, mul_one, haπ] at hπd
    exact hπd

end DartLean
