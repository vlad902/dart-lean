module

public import DartLean.Slop.PI.PIChainDomainCentralCutoff
public import DartLean.Slop.Radicals.JacobsonQuasiRegular
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

namespace DartLean.PIDistribSI

/-! # Nilpotent endomorphisms of faithful uniserial modules over PI chain domains -/

open MulOpposite

variable {D : Type*} [Ring D]
variable {M : Type*} [AddCommGroup M] [Module Dᵐᵒᵖ M]

private theorem pow_end_apply_of_eq_smul (f : Module.End Dᵐᵒᵖ M) {y : M} {d : D}
    (hy : f y = op d • y) (n : ℕ) : (f ^ n) y = op (d ^ n) • y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hy, ← mul_smul, ← op_mul]
    rw [pow_succ' d]

private theorem end_apply_mem_cyclic_of_isNilpotent
    (hM : ∀ a b : M, (∃ q : D, a = op q • b) ∨ ∃ q : D, b = op q • a)
    {f : Module.End Dᵐᵒᵖ M} (hf : IsNilpotent f) (y : M) : ∃ d : D, f y = op d • y := by
  rcases hM (f y) y with hd | ⟨d, hd⟩
  · exact hd
  obtain ⟨n, hn⟩ := hf
  have H (k : ℕ) : y = op (d ^ k) • (f ^ k) y := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc y = op d • f y := hd
        _ = op d • f (op (d ^ k) • (f ^ k) y) := by
          congr 2
        _ = _ := by
          rw [map_smul, ← mul_smul, ← op_mul, ← pow_succ d, pow_succ' f, mul_apply_eq_comp]
  have hy : y = 0 := by simpa [hn] using H n
  exact ⟨0, by simp [hy]⟩

private theorem eq_zero_of_eq_radical_smul {v : M} {k : D} (hk : k ∈ Ring.jacobson D)
    (he : v = op k • v) : v = 0 := by
  have hz : (1 - op k : Dᵐᵒᵖ) • v = 0 := by
    rw [sub_smul, one_smul, ← he, sub_self]
  have hw : IsUnit (1 - op k : Dᵐᵒᵖ) := by
    rw [← op_one, ← op_sub, isUnit_op]
    exact TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hk
  obtain ⟨U, hU⟩ := hw
  rw [← hU] at hz
  have := congrArg (fun z : M => (↑U⁻¹ : Dᵐᵒᵖ) • z) hz
  simpa only [smul_zero, ← mul_smul, Units.inv_mul, one_smul] using this

/-- A faithful uniserial module over a PI chain domain with nonzero
Jacobson radical admits no nonzero nilpotent endomorphism. -/
theorem eq_zero_of_isNilpotent_end_of_pi [IsDomain D] [FaithfulSMul Dᵐᵒᵖ M]
    (hD : ∀ a b : D, (∃ q, a = b * q) ∨ ∃ q, b = a * q)
    (hM : ∀ a b : M, (∃ q : D, a = op q • b) ∨ ∃ q : D, b = op q • a)
    (hpi : P_51 D) {j : D} (hj : j ≠ 0) (hjJ : j ∈ Ring.jacobson D)
    {f : Module.End Dᵐᵒᵖ M} (hf : IsNilpotent f) : f = 0 := by
  classical
  by_contra hf0
  obtain ⟨y, hy⟩ : ∃ y : M, f y ≠ 0 := by
    by_contra H
    push Not at H
    exact hf0 (LinearMap.ext H)
  obtain ⟨d, hd⟩ := end_apply_mem_cyclic_of_isNilpotent hM hf y
  have hd0 : d ≠ 0 := by rintro rfl; simp only [op_zero, zero_smul] at hd; exact hy hd
  obtain ⟨h, hh, hcut⟩ := exists_central_cutoff hD hpi hd0 hj hjJ
  have hh0 : (h : D) ≠ 0 := fun h0 => hh (Subtype.ext h0)
  obtain ⟨n, hn⟩ := hf
  have hlarge (z : M) (t : D) (ht : y = op t • z) : op ((h : D) ^ n) • z = 0 := by
    obtain ⟨e, he⟩ := end_apply_mem_cyclic_of_isNilpotent hM ⟨n, hn⟩ z
    have hfy : f y = op (e * t) • z := by
      conv_lhs => rw [ht]
      rw [map_smul, he, ← mul_smul, ← op_mul]
    rcases hD e (h : D) with ⟨r, hr⟩ | ⟨b, hb⟩
    · obtain ⟨k, hkJ, hk⟩ := hcut r t
      have hfEq : f y = op k • f y := by
        conv_lhs => rw [hfy, hr, hk]
        conv_rhs => rw [hd, ht]
        simp only [op_mul, mul_smul]
      exact (hy (eq_zero_of_eq_radical_smul hkJ hfEq)).elim
    · have he0 : e ≠ 0 := by rintro rfl; simp only [zero_mul, ZeroMemClass.coe_eq_zero] at hb; exact hh hb
      have hcomm : Commute e b := by
        change e * b = b * e
        apply mul_left_cancel₀ he0
        rw [← mul_assoc e b e, ← hb, Subring.mem_center_iff.mp h.property e]
      have hp := pow_end_apply_of_eq_smul f he n
      rw [hn, LinearMap.zero_apply] at hp
      rw [hb, hcomm.mul_pow, op_mul, mul_smul, ← hp, smul_zero]
  have hy' := hlarge y 1 (by simp)
  have han (x : M) : op ((h : D) ^ n) • x = 0 := by
    rcases hM y x with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact hlarge x t ht
    · have hcomm : Commute t (h : D) := Subring.mem_center_iff.mp h.property t
      rw [ht, ← mul_smul, ← op_mul, (hcomm.pow_right n).eq,
        op_mul, mul_smul, hy', smul_zero]
  have hz : op ((h : D) ^ n) = (0 : Dᵐᵒᵖ) := eq_of_smul_eq_smul (fun x => by rw [han x, zero_smul])
  exact pow_ne_zero n hh0 (op_injective (by simpa only [op_zero] using hz))

end DartLean.PIDistribSI
