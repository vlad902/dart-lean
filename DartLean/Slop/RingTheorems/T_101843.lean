module

public import DartLean.Slop.RingTheorems.T_101550
public import DartLean.Slop.Localization.OreOfRegularUnits
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

/-! # Ore conditions for semiperfect left IN rings with essential left socle

The top is unit regular, so multiplying a regular element by a unit makes its
residue idempotent. Lift that idempotent and use two unit factors to make the
regular element diagonal, with entries the lifted idempotent and a radical
element in the complementary corner. The IN graph argument forces the cross
corner to vanish. Every element of the left socle in the complementary left
ideal is then killed by the regular element, so essentiality makes that
complement zero. No published source for this implication was found.
-/

namespace DartLean

variable {R : Type*} [Ring R]

local notation "J" => Ring.jacobson R
local notation "π" => Ideal.Quotient.mk J

private theorem isUnit_of_regular_diagonal (hIN : P_106.left R) (hS : P_101.left R)
    {e t : R} (he : IsIdempotentElem e) (het : e * t = 0) (hte : t * e = 0)
    (ht : t ∈ J) (hreg : e + t ∈ nonZeroDivisors R) : IsUnit (e + t) := by
  let f := 1 - e
  have hf : IsIdempotentElem f := he.one_sub
  have hfe : f * e = 0 := by
    dsimp [f]
    rw [sub_mul, one_mul, he.eq, sub_self]
  have htf : t * f = t := by dsimp [f]; rw [mul_sub, mul_one, hte, sub_zero]
  have cross (r : R) : e * r * f = 0 := by
    let y := e * r * f
    have hfy : f * y = 0 := by dsimp [y]; rw [← mul_assoc, ← mul_assoc, hfe, zero_mul, zero_mul]
    have hye : y * e = 0 := by dsimp [y]; rw [mul_assoc, hfe, mul_zero]
    obtain ⟨a, ha⟩ := T101550.eq_mul_of_cross hIN hf (w := y * t) (v := y)
      (by rw [mul_assoc, htf]) hfy (fun x hx => (mem_nonZeroDivisors_iff.mp hreg).2 _ (by
        rw [mul_add, mul_assoc x y e, hye, mul_assoc x y t, hx, mul_zero, add_zero]))
    have hta : t * a ∈ J := (Ring.jacobson R).mul_mem_right _ ht
    have hz : y * (1 - t * a) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← ha, sub_self]
    exact (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hta).mul_left_eq_zero.mp hz
  have hf0 : f = 0 := by
    by_contra hf0
    have hspan : (Ideal.span {f} : Ideal R) ≠ ⊥ := by simpa using hf0
    obtain ⟨x, ⟨hxS, hxf⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hS _ hspan)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hxf
    have hx : (e + t) * x = 0 := by
      rw [add_mul, ← hr, ← mul_assoc e, cross, hr, jacobson_mul_socle_eq_zero ht hxS, add_zero]
    exact hx0 ((mem_nonZeroDivisors_iff.mp hreg).1 _ hx)
  have he1 : e = 1 := (sub_eq_zero.mp hf0).symm
  have ht0 : t = 0 := by simpa only [he1, one_mul] using het
  rw [he1, ht0, add_zero]
  exact isUnit_one

private theorem regular_units (h25 : P_25 R) (hIN : P_106.left R) (hS : P_101.left R) :
    ∀ s ∈ nonZeroDivisors R, IsUnit s := by
  have : IsArtinianRing (R ⧸ J) := h25.1
  have : IsSemisimpleRing (R ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  intro s hs
  obtain ⟨vbar, hvbar⟩ := isUnitRegular_of_isSemisimpleRing (R ⧸ J) (π s)
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (I := J) (vbar : R ⧸ J)
  obtain ⟨V, rfl⟩ := isUnit_of_isUnit_quotient_jacobson R (hv ▸ vbar.isUnit)
  let a := s * (V : R)
  have ha : a ∈ nonZeroDivisors R := (nonZeroDivisors R).mul_mem hs V.isUnit.mem_nonZeroDivisors
  have haidem : IsIdempotentElem (π a) := by
    change π a * π a = π a
    rw [show π a = π s * vbar by dsimp [a]; rw [map_mul, hv], ← mul_assoc, ← hvbar]
  obtain ⟨e, he, hebar⟩ := h25.2 a haidem
  let f := 1 - e
  have hef : e * f = 0 := by dsimp [f]; rw [mul_sub, mul_one, he.eq, sub_self]
  have hfe : f * e = 0 := by dsimp [f]; rw [sub_mul, one_mul, he.eq, sub_self]
  have hv1 : π (a + f) = 1 := by rw [map_add, ← hebar]; simp [f]
  obtain ⟨U, hU⟩ := isUnit_of_isUnit_quotient_jacobson R (hv1 ▸ isUnit_one)
  let w := (↑U⁻¹ : R) * a
  have hw : w ∈ nonZeroDivisors R :=
    (nonZeroDivisors R).mul_mem (U⁻¹).isUnit.mem_nonZeroDivisors ha
  have hwe : w * e = e := by
    calc
      w * e = (↑U⁻¹ : R) * ((a + f) * e) := by
        dsimp [w]
        rw [add_mul, hfe, add_zero, mul_assoc]
      _ = e := by rw [← hU, ← mul_assoc, U.inv_mul, one_mul]
  have hπU : π (U : R) = 1 := hU ▸ hv1
  have hπUinv : π (↑U⁻¹ : R) = 1 := by
    have h := congrArg π U.inv_mul
    rwa [map_mul, hπU, mul_one, map_one] at h
  have hwbar : π w = π e := by dsimp [w]; rw [map_mul, hπUinv, one_mul, hebar]
  let b := e * w * f
  let t := f * w * f
  have hb : b ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
    dsimp [b]
    rw [map_mul, map_mul, hwbar, ← map_mul, he.eq, ← map_mul, hef, map_zero])
  have ht : t ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
    dsimp [t]
    rw [map_mul, map_mul, hwbar, ← map_mul, hfe, map_zero, zero_mul])
  have hB := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hb
  have hwt : w * (1 - b) = e + t := by
    have hwb : w * b = b := by
      dsimp [b]
      rw [← mul_assoc, ← mul_assoc, hwe]
    rw [mul_sub, mul_one, hwb]
    calc
      w - b = w * e + w * f - b := by dsimp [f]; rw [mul_sub, mul_one]; abel
      _ = e + t := by
        rw [hwe]
        dsimp [b, t, f]
        rw [sub_mul, one_mul]
        noncomm_ring
  have hreg : e + t ∈ nonZeroDivisors R :=
    hwt ▸ (nonZeroDivisors R).mul_mem hw hB.mem_nonZeroDivisors
  have hunit := isUnit_of_regular_diagonal hIN hS he
    (show e * t = 0 by dsimp [t]; rw [← mul_assoc, ← mul_assoc, hef, zero_mul, zero_mul])
    (show t * e = 0 by dsimp [t]; rw [mul_assoc, hfe, mul_zero]) ht hreg
  obtain ⟨B, hB'⟩ := hB
  have hwu : IsUnit w := by
    have h := hunit.mul B⁻¹.isUnit
    rw [← hwt, ← hB', mul_assoc, B.mul_inv, mul_one] at h
    exact h
  have hau : IsUnit a := by
    simpa only [w, ← mul_assoc, U.mul_inv, one_mul] using U.isUnit.mul hwu
  simpa only [a, mul_assoc, V.mul_inv, mul_one] using hau.mul V⁻¹.isUnit

/-- Semiperfect left IN rings with essential left socle satisfy both Ore conditions. -/
@[dart_ring_theorem]
theorem T_101843 :
    P_25 R ∧ P_106.left R ∧ P_101.left R → P_94.left R ∧ P_94.right R :=
  fun ⟨h25, hIN, hS⟩ => P_94_left_right_of_forall_isUnit (regular_units h25 hIN hS)

/-- The opposite-ring form. -/
theorem T_101843_right :
    P_25 R ∧ P_106.right R ∧ P_101.right R → P_94.left R ∧ P_94.right R :=
  fun ⟨h25, hIN, hS⟩ => by
    obtain ⟨hl, hr⟩ := T_101843 (R := Rᵐᵒᵖ) ⟨P_25.symmetric h25, hIN, hS⟩
    exact ⟨(RingProperty.left_iff_right_op R).mpr hr, hl⟩

end DartLean
