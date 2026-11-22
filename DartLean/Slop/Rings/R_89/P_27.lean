module

public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Rings.R_89.Def

@[expose] public section

open Polynomial

namespace DartLean

/-- `RING_000089` (`ℚ[t², t³]`) does not have stable range 1 (`PROP_000027`): with `a = t²`,
`b = 1 + t⁴`, `x = -t²` we have `x a + b = 1`, but `t² + s (1 + t⁴)` is a non-constant polynomial
for every `s ∈ ℚ[t]` (degree `2` if `s = 0`, degree `≥ 4` otherwise). -/
@[dart_ring_property]
theorem not_P_27_R_89 : ¬ P_27 R_89 := by
  intro h
  let a : R_89 := ⟨(X : ℚ[X]) ^ 2, X_pow_mem_R_89 (by omega)⟩
  let b : R_89 := ⟨1 + (X : ℚ[X]) ^ 4, by
    rw [mem_R_89]; simp [coeff_one, coeff_X_pow]⟩
  let x : R_89 := ⟨-(X : ℚ[X]) ^ 2, by
    rw [mem_R_89]; simp [coeff_X_pow]⟩
  have hx : x * a + b = 1 := by
    apply Subtype.ext
    simp only [x, a, b]
    push_cast
    ring
  refine StableRangeRefute.not_isStableRange1_of_hom (R_89.val : R_89 →ₐ[ℚ] ℚ[X]).toRingHom a b x hx
    ?_ (p₂₇_iff_isStableRange1.mp h)
  intro s hs
  have hnd := natDegree_eq_zero_of_isUnit hs
  change ((X : ℚ[X]) ^ 2 + s * (1 + X ^ 4)).natDegree = 0 at hnd
  have h1 : (1 + (X : ℚ[X]) ^ 4) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) h0
    simp at this
  have h2 : (1 + (X : ℚ[X]) ^ 4).natDegree = 4 := by
    rw [add_comm]; exact natDegree_X_pow_add_C (n := 4) (r := 1)
  by_cases hs0 : s = 0
  · subst hs0
    simp at hnd
  · have h3 : (s * (1 + (X : ℚ[X]) ^ 4)).natDegree = s.natDegree + 4 := by
      rw [natDegree_mul hs0 h1, h2]
    have h4 : ((X : ℚ[X]) ^ 2).natDegree < (s * (1 + (X : ℚ[X]) ^ 4)).natDegree := by
      rw [h3]; simp
    rw [natDegree_add_eq_right_of_natDegree_lt h4, h3] at hnd
    omega

end DartLean
