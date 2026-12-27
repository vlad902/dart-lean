module

public import DartLean.Slop.EventuallyToeplitz.SterS

/-! # Elementary matrix units for `SterS.E A`

Elementary matrix units for Šter's `SterS.E A`: `elemAt i j`, `elemAt_apply`, `elemAt_mul`,
`elemAt_ne_zero` (`[Nontrivial A]`), `rowsVanish_elemAt` and **`elemAt_mem_sub`** (a diagonal
`elemAt n n` always lies in `SterS.sub A F` — its rows vanish past `n`, so both the Toeplitz and the
`F`-tail conditions hold trivially). Gives the orthogonal-idempotent family for `R_83`'s
`DIM_000002`.
-/

@[expose] public section

namespace DartLean

namespace SterS

variable {A : Type u} [Ring A]

/-- The `(i0, j0)` elementary matrix unit of `E A = M_ℕ(A)`: reads off the `j0`-th coordinate of
the input column and re-emits it at row `i0`. -/
noncomputable def elemAt (i0 j0 : ℕ) : E A :=
  (Finsupp.lsingle i0).comp (FunLike.evalLinearMap Aᵐᵒᵖ (W A) j0)

theorem elemAt_apply (i0 j0 : ℕ) (v : W A) :
    (elemAt i0 j0 : E A) v = Finsupp.single i0 (v j0) := rfl

/-- **The matrix-unit product law.** -/
theorem elemAt_mul (i0 j0 k0 l0 : ℕ) :
    (elemAt i0 j0 : E A) * elemAt k0 l0 = if j0 = k0 then elemAt i0 l0 else 0 := by
  apply LinearMap.ext
  intro v
  simp only [mul_apply_eq_comp, elemAt_apply, Finsupp.single_apply]
  by_cases h : j0 = k0
  · simp [h, elemAt_apply]
  · simp [h]

theorem elemAt_ne_zero [Nontrivial A] (i0 j0 : ℕ) : (elemAt i0 j0 : E A) ≠ 0 := by
  intro h
  have h0 : (elemAt i0 j0 : E A) (e j0) = 0 := by rw [h]; rfl
  rw [elemAt_apply, e, Finsupp.single_eq_same] at h0
  have h1 : ((Finsupp.single i0 (1 : A) : W A)) i0 = (0 : W A) i0 := congrArg (· i0) h0
  simp only [Finsupp.single_eq_same, FunLike.coe_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- `elemAt i0 j0` has only rows `< i0 + 1` nonzero. -/
theorem rowsVanish_elemAt (i0 j0 : ℕ) : RowsVanish (i0 + 1) (elemAt i0 j0 : E A) := by
  intro v i hi
  rw [elemAt_apply]
  have hne : i ≠ i0 := by omega
  simp [hne]

variable (F : Type v) [CommRing F] [Algebra F A]

/-- `elemAt i0 j0` lies in Šter's ring `S(A, F)`: it has all rows past `i0` vanish, which gives
both the Toeplitz half (`isToeplitzTail_of_rowsVanish`) and the `F`-tail half (all entries past
row `i0` are `0 ∈ F`). -/
theorem elemAt_mem_sub (i0 j0 : ℕ) : (elemAt i0 j0 : E A) ∈ sub A F := by
  refine ⟨isToeplitzTail_of_rowsVanish (rowsVanish_elemAt i0 j0), i0 + 1, fun i j hi => ?_⟩
  rw [(rowsVanish_elemAt i0 j0).entry hi j]
  exact Subring.zero_mem _

end SterS

end DartLean
