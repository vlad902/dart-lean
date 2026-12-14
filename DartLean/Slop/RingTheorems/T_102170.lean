module

public import DartLean.Slop.RingTheorems.T_102170.Hull
public import DartLean.Slop.RingTheorems.T_101638
public import DartLean.RingTheorems.T_107

@[expose] public section

/-! # Left Bézout right FPF rings are left Ore

An injective hull of the right regular module is directly finite, so an injective
left multiplication has essential image. This gives right cancellation for the
left factor of a regular product. Once both factors are regular, the cyclic
relation module yields a matrix with a left inverse. Stable finiteness makes
the inverse two-sided, which gives a regular Ore coefficient. No published
source for this implication was found.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

private theorem left_factor_regular [IsBezout R] [IsDedekindFiniteMonoid R]
    (hfpf : P_79.right R) {y d : R} (h : y * d ∈ nonZeroDivisors R) :
    y ∈ nonZeroDivisors R := by
  have hd := DedekindFiniteBezoutOre.regular_right_factor h
  have hess : IsEssential (Ideal.span {op d} : Ideal Rᵐᵒᵖ) :=
    FPFCrossed.essential_span_of_cancel hfpf (fun x hx =>
      unop_injective ((mem_nonZeroDivisors_iff.mp hd).1 x.unop (congrArg unop hx)))
  refine mem_nonZeroDivisors_iff.mpr ⟨?_, fun t ht =>
    (mem_nonZeroDivisors_iff.mp h).2 t (by rw [← mul_assoc, ht, zero_mul])⟩
  intro t ht
  by_contra hne
  have htspan : (Ideal.span {op t} : Ideal Rᵐᵒᵖ) ≠ ⊥ := by simpa using hne
  obtain ⟨z, ⟨hzd, hzt⟩, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ htspan)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hzd
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hzt
  have hzero : (y * d) * a.unop = 0 := by
    have hba : t * b.unop = d * a.unop := congrArg unop hb
    rw [mul_assoc, ← hba, ← mul_assoc, ht, zero_mul]
  have ha : a = 0 := unop_injective ((mem_nonZeroDivisors_iff.mp h).1 _ hzero)
  exact hz (by rw [ha, zero_mul])

@[dart_ring_theorem]
theorem T_102170 : P_67.left R ∧ P_79.right R → P_94.left R := by
  rintro ⟨hb, hfpf⟩
  let : IsBezout R := hb
  let : IsStablyFiniteRing R := T_101989 hfpf
  let : IsDedekindFiniteMonoid R := T_107 (T_101989 hfpf)
  refine DedekindFiniteBezoutOre.leftOre_of_syzygy (left_factor_regular hfpf)
    (fun {x y α β c q p r} hy hq hp hpq hr hrq => ?_)
  let M : Matrix (Fin 2) (Fin 2) R := !![p, x; r, y]
  let N : Matrix (Fin 2) (Fin 2) R := !![c, q; α, β]
  have hMN : M * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply_fin_two, M, N, hp, hpq, hr, hrq]
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  have hrow : c * p + q * r = 1 := by
    simpa [mul_apply_fin_two, M, N] using congrFun (congrFun hNM 0) 0
  refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
  · intro w hw
    have hα : α * w = 0 := (mem_nonZeroDivisors_iff.mp hy).1 _ (by
      simpa only [add_mul, mul_assoc, hw, mul_zero, zero_add, zero_mul] using congrArg (· * w) hr)
    simpa only [add_mul, mul_assoc, hw, hα, mul_zero, add_zero, one_mul] using
      (congrArg (· * w) hp).symm
  · intro w hw
    have hwq : w * q = 0 := (mem_nonZeroDivisors_iff.mp hy).2 _ (by
      simpa [mul_add, ← mul_assoc, hw] using congrArg (w * ·) hq)
    simpa only [mul_add, ← mul_assoc, hw, hwq, zero_mul, add_zero, mul_one] using
      (congrArg (w * ·) hrow).symm

/-- The opposite-ring form. -/
theorem T_102170_mirror : P_67.right R ∧ P_79.left R → P_94.right R :=
  fun ⟨hb, hfpf⟩ => T_102170 (R := Rᵐᵒᵖ) ⟨hb, (RingProperty.left_iff_right_op R).mp hfpf⟩

end DartLean
