module

public import DartLean.Slop.QuasiFrobenius.KaschNonsingular

public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import Mathlib.RingTheory.Polynomial.Opposites

@[expose] public section

universe u

namespace DartLean

/-! # Right McCoy rings: maximal left ideals with nonzero right annihilator are two-sided (T_100832)

* `McCoyKaschQD.exists_mul_coeff_eq_zero_of_P_156_right`: `P_156.right R` unpacked to the right
  McCoy sentence on `R[X]`: `f g = 0`, `f, g ≠ 0` ⟹ `f r = 0` for some `r ≠ 0`.
* `McCoyKaschQD.mul_mem_of_P_156_right`: in a right McCoy ring a maximal left ideal `N` with
  `N y = 0` for some `y ≠ 0` is two-sided.  If `n ∈ N` and `n a ∉ N`, then `N = l(y)` and
  `1 = m + w n a` (`m ∈ N`), so `y = w n a y`.  With `c = w n`, `d = a c - 1`:
  `(c + d X)(y + a y X) = 0` (`c y = 0`, `c a y = y`, `d y = -y`, `d a y = 0`), while
  `c r = d r = 0` forces `r = a c r - d r = 0`.
* `McCoyKaschQD.P_96_left_of_P_81_left_of_P_156_right`: right McCoy ∧ left Kasch ⟹ left quasi-duo.
-/

namespace McCoyKaschQD

open Polynomial

variable {R : Type u} [Ring R]

/-- `P_156.right R` is the right McCoy sentence on `R[X]`. -/
theorem exists_mul_coeff_eq_zero_of_P_156_right (h : P_156.right R) {f g : R[X]} (hf : f ≠ 0)
    (hg : g ≠ 0) (hfg : f * g = 0) : ∃ r : R, r ≠ 0 ∧ ∀ i, f.coeff i * r = 0 := by
  set F : Rᵐᵒᵖ[X] := opRingEquiv R (MulOpposite.op g) with hF
  set G : Rᵐᵒᵖ[X] := opRingEquiv R (MulOpposite.op f) with hG
  have hF0 : F ≠ 0 := by
    rw [hF, Ne, map_eq_zero_iff _ (opRingEquiv R).injective]
    simpa using hg
  have hG0 : G ≠ 0 := by
    rw [hG, Ne, map_eq_zero_iff _ (opRingEquiv R).injective]
    simpa using hf
  have hFG : F * G = 0 := by
    rw [hF, hG, ← map_mul, ← MulOpposite.op_mul, hfg, MulOpposite.op_zero, map_zero]
  obtain ⟨r, hr, hrG⟩ := h F G hF0 hG0 hFG
  refine ⟨r.unop, by simpa using hr, fun i => ?_⟩
  have := congrArg (fun p => p.coeff i) hrG
  simp only [coeff_C_mul, coeff_zero, hG, coeff_opRingEquiv, MulOpposite.unop_op] at this
  have := congrArg MulOpposite.unop this
  simpa using this

/-- In a right McCoy ring, a maximal left ideal killing a nonzero element on the
left is two-sided. -/
theorem mul_mem_of_P_156_right (h156 : P_156.right R) {N : Ideal R} (hN : N.IsMaximal) {y : R}
    (hy0 : y ≠ 0) (hNy : ∀ n ∈ N, n * y = 0) (n : R) (hn : n ∈ N) (a : R) : n * a ∈ N := by
  by_contra hna
  obtain ⟨w, m, hm, hwm⟩ := hN.exists_inv hna
  have hy : y = w * (n * a) * y := by
    have h1 : y = (w * (n * a) + m) * y := by rw [hwm, one_mul]
    rw [add_mul, hNy m hm, add_zero] at h1
    exact h1
  set c := w * n with hc
  set d := a * c - 1 with hd
  have hcy : c * y = 0 := by rw [hc, mul_assoc, hNy n hn, mul_zero]
  have hcay : c * (a * y) = y := by
    rw [hc]; conv_rhs => rw [hy]
    noncomm_ring
  have hdy : d * y = -y := by rw [hd, sub_mul, mul_assoc, hcy]; simp
  have hday : d * (a * y) = 0 := by rw [hd, sub_mul, mul_assoc, hcay]; simp
  set f : R[X] := C c + C d * X with hf
  set g : R[X] := C y + C (a * y) * X with hg
  have hfg : f * g = 0 := by
    have : f * g = C (c * y) + C (c * (a * y) + d * y) * X + C (d * (a * y)) * X ^ 2 := by
      rw [hf, hg]
      simp only [add_mul, mul_add, C_mul, C_add, mul_assoc, pow_two, X_mul_C]
      rw [X_mul (p := C a * (C y * X))]
      simp only [mul_assoc]
      abel
    rw [this, hcy, hcay, hdy, hday]
    simp
  have hg0 : g ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff 0) h
    simp only [hg, coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_zero, mul_zero, add_zero,
      coeff_zero] at this
    exact hy0 this
  have hf0 : f ≠ 0 := by
    intro h
    have h0 := congrArg (fun p => p.coeff 0) h
    simp only [hf, coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_zero, mul_zero, add_zero,
      coeff_zero] at h0
    apply hy0
    rw [← hcay, h0, zero_mul]
  obtain ⟨r, hr0, hr⟩ := exists_mul_coeff_eq_zero_of_P_156_right h156 hf0 hg0 hfg
  have hcr : c * r = 0 := by simpa [hf] using hr 0
  have hdr : d * r = 0 := by simpa [hf] using hr 1
  apply hr0
  have : r = a * (c * r) - d * r := by rw [hd]; noncomm_ring
  rw [this, hcr, hdr]; simp

/-- **T_100832**: right McCoy ∧ left Kasch ⟹ left quasi-duo. -/
theorem P_96_left_of_P_81_left_of_P_156_right (h81 : P_81.left R) (h156 : P_156.right R) :
    P_96.left R := by
  intro N hN n hn a
  obtain ⟨y, hy0, hy⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81 hN
  exact mul_mem_of_P_156_right h156 hN hy0 hy n hn a

end McCoyKaschQD

end DartLean
