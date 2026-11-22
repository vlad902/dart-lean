module

public import DartLean.Slop.Rings.R_31.BergmanSeparatingPoint

@[expose] public section

namespace DartLean

open Set

/-! # Rational translations lie in Bergman's group `G`

`DartLean/Slop/Rings/R_31/BergmanSeparatingPoint.lean` records that the central translation `c : x ↦ x + 1`
lies in `G` because the constant function `1` is a (degree-`0`) truncated Fourier series with
rational coefficients.  Exactly the same argument puts **every rational translation**
`x ↦ x + q` in `G`, and that is the only concrete supply of elements of `G` the
`RING_000031` cells need: it produces elements of Chatters–Hajarnavis' `T` whose value at the
separating point `p` is `p + q` for any prescribed rational `q ∈ [0, 1)`.
-/

/-- Every **rational constant** is a truncated Fourier series: take `n = 0`, `a₀ = q`, `b₀ = 0`.
(The `k = 0` term of `fourierSum` is `a₀ cos 0 = a₀`.) -/
theorem const_mem_F (q : ℚ) : (fun _ : ℝ => (q : ℝ)) ∈ F := by
  refine ⟨0, fun _ => q, fun _ => 0, ?_⟩
  funext x
  simp [fourierSum]

namespace AnalyticTrans

/-- The translation `x ↦ x + r`, an element of `W` for every real `r`. -/
def shift (r : ℝ) : AnalyticTrans where
  toFun x := x + r
  analyticAt' _ := analyticAt_id.fun_add analyticAt_const
  deriv_pos' x := by simp
  surjective' y := ⟨y - r, by ring⟩
  map_add_one' _ := by ring

@[simp] theorem shift_apply (r x : ℝ) : shift r x = x + r := rfl

@[simp] theorem shift_zero : shift 0 = 1 := ext fun x => by simp

@[simp] theorem shift_one : shift 1 = c := ext fun x => by simp

theorem shift_mul_shift (r s : ℝ) : shift r * shift s = shift (r + s) :=
  ext fun x => by rw [mul_apply, shift_apply, shift_apply, shift_apply, add_assoc, add_comm s r]

/-- A rational translation is one of Chatters–Hajarnavis' generators of `G`. -/
theorem shift_mem_bergmanGen (q : ℚ) : shift (q : ℝ) ∈ BergmanGen :=
  ⟨fun _ => (q : ℝ), const_mem_F q, fun _ => rfl⟩

/-- **Every rational translation lies in `G`.** -/
theorem shift_mem_bergmanG (q : ℚ) : shift (q : ℝ) ∈ BergmanG :=
  Subgroup.subset_closure (shift_mem_bergmanGen q)

end AnalyticTrans

end DartLean
