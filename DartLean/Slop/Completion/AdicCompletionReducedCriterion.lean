module

public import Mathlib.RingTheory.AdicCompletion.Algebra

@[expose] public section

/-! # A criterion for the adic completion to be reduced

`isReduced_adicCompletion_of_pow_mem`: if for every `k` and `n` there is `M` with
`r ^ (k + 1) ∈ I ^ M → r ∈ I ^ n`, then `AdicCompletion I R` is reduced.  (A nilpotent `ξ` with
`ξ^(k+1) = 0` has, at level `M`, a representative `r` with `r^(k+1) ∈ I^M`, hence `r ∈ I^n`,
which is the level-`n` component of `ξ`.) -/

namespace DartLean

open AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Compatibility of the levels of `evalₐ`. -/
theorem evalₐ_eq_factor (ξ : AdicCompletion I R) {n M : ℕ} (h : n ≤ M) :
    evalₐ I n ξ = Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (evalₐ I M ξ) := by
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I R ξ
  rw [evalₐ_mk, evalₐ_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have := x.prop h
  rw [SModEq.sub_mem] at this
  have e : (I ^ n • ⊤ : Submodule R R) = I ^ n := by ext; simp
  rw [e] at this
  exact this

/-- **Reducedness criterion for `R̂`**: uniform "root extraction" from `I`-adic powers. -/
theorem isReduced_adicCompletion_of_pow_mem
    (h : ∀ k n : ℕ, ∃ M, n ≤ M ∧ ∀ r : R, r ^ (k + 1) ∈ I ^ M → r ∈ I ^ n) :
    IsReduced (AdicCompletion I R) := by
  refine ⟨fun ξ ⟨k, hk⟩ => ext_evalₐ fun n => ?_⟩
  rcases k with _ | k
  · rw [pow_zero] at hk
    have : (1 : AdicCompletion I R) = 0 := hk
    rw [map_zero]
    calc evalₐ I n ξ = evalₐ I n (ξ * 1) := by rw [mul_one]
      _ = 0 := by rw [this, mul_zero, map_zero]
  obtain ⟨M, hnM, hM⟩ := h k n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I M ξ)
  have hpow : r ^ (k + 1) ∈ I ^ M := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, hr, ← map_pow, hk, map_zero]
  rw [evalₐ_eq_factor I ξ hnM, ← hr, Ideal.Quotient.factor_mk, map_zero,
    Ideal.Quotient.eq_zero_iff_mem]
  exact hM r hpow

end DartLean
