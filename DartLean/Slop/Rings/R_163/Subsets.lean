module

public import DartLean.Ring
public import DartLean.Slop.Rings.R_163.P_156

@[expose] public section

namespace DartLean

open Polynomial

/-! # Zero divisors of `RING_000163`

Camillo–Nielsen's McCoy ring `R = 𝔽₂⟨Σ_∞⟩/(C_∞)` (V. Camillo, P. P. Nielsen, *McCoy rings and
zero-divisors*, J. Pure Appl. Algebra **212** (2008) 599–615, §3) is connected graded, and its
zero divisors (`SUB_000009`) are exactly the augmentation ideal `ker ε`:

* if `ε(r) = 0`, the variable `x_S` attached to the finite set `S` of variables occurring in `r`
  kills every such variable on the left, hence `x_S r = 0` with `x_S ≠ 0`;
* if `ε(r) = 1`, the lowest-grade component of `z r` (resp. `r z`) is that of `z`, so `r` is
  regular on both sides.  Both halves are the two cases of the McCoy proof in `P_156.lean`,
  applied to constant polynomials. -/

/-- **`SUB_000009` for `RING_000163`**: the zero divisors are exactly the augmentation ideal. -/
theorem R_163_mem_zeroDivisors_iff (x : R_163) : x ∈ zeroDivisors R_163 ↔ eps163 x = 0 := by
  constructor
  · intro hr
    by_contra hε
    refine hr ⟨fun z hz => ?_, fun z hz => ?_⟩
    · -- `x * z = 0`
      by_contra hz0
      have hC : C z ≠ 0 := by rwa [Ne, C_eq_zero]
      have h := eps163_coeff_eq_zero' (f := C x) hC (by rw [← C_mul, hz, C_0]) 0
      exact hε (by simpa using h)
    · -- `z * x = 0`
      by_contra hz0
      have hC : C z ≠ 0 := by rwa [Ne, C_eq_zero]
      have h := eps163_coeff_eq_zero (g := C x) hC (by rw [← C_mul, hz, C_0]) 0
      exact hε (by simpa using h)
  · intro hε hr
    obtain ⟨T, hT⟩ := exists_adj163 x
    have h := mul_eq_smul_of_mem_adj163 (fun v hv => killer163_mul hv) hT
    rw [hε, map_zero, zero_mul] at h
    exact killer163_ne_zero T (hr.2 _ h)

/-- `zeroDivisors R_163` as a set (`R_163_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_163_zeroDivisors_eq :
    (zeroDivisors R_163 : Set R_163) = {x : R_163 | eps163 x = 0} :=
  Set.ext fun y => R_163_mem_zeroDivisors_iff (x := y)

end DartLean
