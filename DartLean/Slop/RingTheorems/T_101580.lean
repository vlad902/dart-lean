module

public import DartLean.Slop.Injectivity.FIQuotientDescent
public import DartLean.Slop.Injectivity.VRingQuotientFinite

@[expose] public section

/-! # Strongly π-regular left V, right FI-injective rings are left FI-injective

The maximal right quotient is directly finite by the summation obstruction. General
comparability gives central summands inside the ideals captured by right FI-injectivity.
Strong π-regularity on those summands gives left self-injectivity of the quotient, and
the captured off-diagonal corners then give left FI-injectivity of the original ring.
-/

namespace DartLean

open MulOpposite VRingQuotientFinite

/-- A strongly π-regular left V ring that is right FI-injective is left FI-injective. -/
@[dart_ring_theorem]
theorem T_101580 {R : Type*} [Ring R] :
    P_75.left R ∧ P_108.right R ∧ P_45 R → P_108.left R := by
  rintro ⟨hV, hFI, hπ⟩
  have hns := nonsingular_op hV hFI
  let j := rightMap R
  refine FIQuotientDescent.P_108_left_of_captured_paired_ideals (show Ring.jacobson R = ⊥ from hV R)
    hFI hπ j rightMap_injective (regular_rightQuotient hns) (injective_op_rightQuotient hns)
    (isDedekindFinite_rightQuotient hV hFI) ?_ ?_ ?_
  · intro x hx
    obtain ⟨t, a, ha, ha₀⟩ := MaxLeftQuotientRing.exists_ofRing_mul_eq_ne_zero
      (show x.unop ≠ 0 from fun e => hx (unop_injective e))
    exact ⟨a.unop, j t.unop, fun e => ha₀ (unop_injective e), congrArg op ha.symm⟩
  · intro e he q
    have heo : IsIdempotentElem (op e) := congrArg op he.eq
    have hc := (MaxLeftQuotientRing.capture_offDiagonal hns hFI
      (heo.map MaxLeftQuotientRing.ofRing) ⟨op e, rfl⟩ q.unop).2
    obtain ⟨r, hr⟩ := hc
    refine ⟨r.unop, ?_⟩
    change op (MaxLeftQuotientRing.ofRing r) =
      (1 - op (MaxLeftQuotientRing.ofRing (op e))) * q * op (MaxLeftQuotientRing.ofRing (op e))
    simpa only [op_mul, op_sub, op_one, op_unop, mul_assoc] using congrArg op hr
  · intro p u v hp hpu hup hpv hvp huv a b
    refine capture_of_paired hns hFI (hp.map j) ⟨p, rfl⟩ huv ?_ ?_ ?_ ?_
    · rw [mul_sub, mul_one, hpu, hup, sub_zero]
    · rw [sub_mul, one_mul, hpv, sub_zero, hvp]
    · exact (TwoSidedIdeal.span {j p}).mul_mem_right (a * j p) b
        ((TwoSidedIdeal.span {j p}).mul_mem_left a (j p)
          (TwoSidedIdeal.subset_span (Set.mem_singleton (j p))))

end DartLean
