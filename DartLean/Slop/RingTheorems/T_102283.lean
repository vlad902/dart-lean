module

public import DartLean.Slop.FPF.SqFreeIdealMcCoy
public import DartLean.Slop.RingTheorems.T_102281
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_156.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_102283` — semipotent ∧ left FPF ∧ right McCoy ⟹ left McCoy

**Proof.** By `FPFSqFree.P_156_left_of_sqZero` it suffices that every square-zero `x` lies in
`J(R)`. Suppose `x² = 0`, `x ∉ J(R)`. Semipotence applied to the left ideal `R x` gives a nonzero
idempotent `e = t x`, so `e x = 0`. Put `u = x e`, `v = e t (1 - e)`; then `v u = e`, `u e = u`,
`v e = 0`. In `R[X]` the polynomials `F = 1 - u v + X v`, `G = u - X e` satisfy `F G = 0`, and
both are nonzero; a constant `a` with `F a = 0` has `v a = 0` and `a = u v a = 0`, contradicting
right McCoy. (Since `P_156.right R` is left McCoy of `Rᵐᵒᵖ`, the argument is run in `Rᵐᵒᵖ` with
the factors reversed.)

No published source is known; the proof is this project's own.
-/

namespace T102283

open Polynomial

/-- In a left McCoy ring there are no `a, b, c` with `a ≠ 0`, `b c = a`, `a b = b`,
`a c = 0`. -/
theorem false_of_left_McCoy {S : Type u} [Ring S] (hS : P_156.left S) {a b c : S}
    (ha0 : a ≠ 0) (hbc : b * c = a) (hab : a * b = b) (hac : a * c = 0) : False := by
  have hF : (C b - X * C a : S[X]) ≠ 0 := by
    intro h
    apply ha0
    simpa [coeff_C] using congrArg (fun p => p.coeff 1) h
  have hG : (1 - C c * C b + X * C c : S[X]) ≠ 0 := by
    intro h
    apply ha0
    have h2 : c = 0 := by simpa [coeff_C, coeff_one] using congrArg (fun p => p.coeff 1) h
    rw [← hbc, h2, mul_zero]
  have hFG : (C b - X * C a : S[X]) * (1 - C c * C b + X * C c) = 0 := by
    have e1 : b - b * c * b = 0 := by rw [hbc, hab, sub_self]
    have e2 : b * c - a + a * c * b = 0 := by rw [hbc, hac]; simp
    have : (C b - X * C a : S[X]) * (1 - C c * C b + X * C c)
        = C (b - b * c * b) + X * C (b * c - a + a * c * b) - X ^ 2 * C (a * c) := by
      simp only [C_mul, map_sub, map_add]
      have hXc : ∀ p : S[X], X * p = p * X := fun p => X_mul
      noncomm_ring
      simp only [hXc]
      noncomm_ring
    rw [this, e1, e2, hac]; simp
  obtain ⟨r, hr, hrG⟩ := hS _ _ hF hG hFG
  apply hr
  have h0 : r * (1 - c * b) = 0 := by
    simpa [coeff_C, coeff_one, coeff_C_mul] using congrArg (fun p => p.coeff 0) hrG
  have h1 : r * c = 0 := by
    simpa [coeff_C, coeff_one, coeff_C_mul] using congrArg (fun p => p.coeff 1) hrG
  have : r = r * (1 - c * b) + r * c * b := by noncomm_ring
  rw [this, h0, h1]; simp

/-- Semipotent ∧ right McCoy ⟹ square-zero elements lie in `J(R)`. -/
theorem mem_jacobson_of_sqZero {R : Type u} [Ring R] (h48 : P_48 R) (h156 : P_156.right R)
    (x : R) (hx : x * x = 0) : x ∈ Ring.jacobson R := by
  by_contra hxJ
  obtain ⟨e, he, hee, he0⟩ := h48 (Ideal.span {x}) (fun hle =>
    hxJ (hle (Ideal.mem_span_singleton_self x)))
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp he
  rw [smul_eq_mul] at ht
  have hee' : e * e = e := hee
  have hex : e * x = 0 := by rw [← ht, mul_assoc, hx, mul_zero]
  refine false_of_left_McCoy (S := Rᵐᵒᵖ) h156
    (a := MulOpposite.op e) (b := MulOpposite.op (x * e))
    (c := MulOpposite.op (e * t * (1 - e))) ?_ ?_ ?_ ?_
  · simpa using he0
  · rw [← MulOpposite.op_mul]
    congr 1
    calc e * t * (1 - e) * (x * e) = e * (t * x) * e - e * t * (e * x) * e := by noncomm_ring
      _ = e := by rw [ht, hex, mul_zero, zero_mul, sub_zero, mul_assoc, hee', hee']
  · rw [← MulOpposite.op_mul]
    congr 1
    calc x * e * e = x * (e * e) := by rw [mul_assoc]
      _ = x * e := by rw [hee']
  · rw [← MulOpposite.op_mul]
    have : e * t * (1 - e) * e = e * t * (e - e * e) := by noncomm_ring
    rw [this, hee', sub_self, mul_zero, MulOpposite.op_zero]

end T102283

variable {R : Type u} [Ring R]

/-- **T_102283**: left FPF ∧ semipotent ∧ right McCoy ⟹ left McCoy. -/
@[dart_ring_theorem]
theorem T_102283 : P_79.{u}.left R ∧ P_48 R ∧ P_156.right R → P_156.left R
  | ⟨h79, h48, h156⟩ =>
    FPFSqFree.P_156_left_of_sqZero h79 (T102283.mem_jacobson_of_sqZero h48 h156)

end DartLean
