module

public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import DartLean.Slop.Rings.R_123.Def

@[expose] public section

open PowerSeries IsLocalRing

namespace DartLean

/-! # `RING_000123` is complete local (`PROP_000143`)

`R = ℚ̄ + X ℂ⟦X⟧` is local with `𝔪 = X ℂ⟦X⟧ ∩ R = X ℂ⟦X⟧`, and `𝔪ⁿ = Xⁿ ℂ⟦X⟧` for every `n`
(for `n ≥ 1`, `Xⁿ h = X^{n-1} · (X h)`).  So `𝔪`-adic convergence in `R` is coefficientwise
stabilization: Hausdorff since `⋂ Xⁿ ℂ⟦X⟧ = 0`, and a Cauchy sequence `(fₙ)` converges to the
series whose `k`-th coefficient is that of `f_{k+1}`; its constant term is that of `f₁`, algebraic
over `ℚ`, so the limit lies in `R`. -/

namespace R_123

theorem maximalIdeal_pow_le (n : ℕ) : maximalIdeal R_123 ^ n ≤
    Ideal.comap R_123.subtype (Ideal.span {(X : PowerSeries ℂ) ^ n}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine le_trans (Ideal.mul_mono ih (?_ :
      maximalIdeal R_123 ≤ Ideal.comap R_123.subtype (Ideal.span {(X : PowerSeries ℂ)})))
      (le_trans (Ideal.le_comap_mul R_123.subtype) ?_)
    · intro g hg
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      exact R_123_mem_maximalIdeal.mp hg
    · rw [Ideal.span_singleton_mul_span_singleton, pow_succ]

/-- `𝔪ⁿ` is exactly the set of elements of `R` whose first `n` coefficients vanish. -/
theorem mem_maximalIdeal_pow_iff (n : ℕ) (f : R_123) :
    f ∈ maximalIdeal R_123 ^ n ↔ ∀ k < n, coeff k (f : PowerSeries ℂ) = 0 := by
  constructor
  · intro hf
    have := maximalIdeal_pow_le n hf
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at this
    exact (PowerSeries.X_pow_dvd_iff).mp this
  · intro hf
    rcases n with _ | n
    · simp
    obtain ⟨h, hh⟩ := (PowerSeries.X_pow_dvd_iff).mpr hf
    have hXh : (X : PowerSeries ℂ) * h ∈ R_123 :=
      mem_R_123_of_constantCoeff_eq_zero (by simp)
    have hfeq : f = x_123 ^ n * ⟨X * h, hXh⟩ := by
      apply Subtype.ext
      change (f : PowerSeries ℂ) = X ^ n * (X * h)
      rw [hh, ← mul_assoc, ← pow_succ]
    rw [hfeq, pow_succ]
    refine Ideal.mul_mem_mul (Ideal.pow_mem_pow ?_ n) ?_
    · exact R_123_mem_maximalIdeal.mpr (by simp [x_123])
    · exact R_123_mem_maximalIdeal.mpr (by simp)

theorem smod_iff (n : ℕ) (f g : R_123) :
    f ≡ g [SMOD (maximalIdeal R_123 ^ n • ⊤ : Submodule R_123 R_123)] ↔
      ∀ k < n, coeff k (f : PowerSeries ℂ) = coeff k (g : PowerSeries ℂ) := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_maximalIdeal_pow_iff]
  refine forall₂_congr fun k _ => ?_
  rw [AddSubgroupClass.coe_sub, map_sub, sub_eq_zero]

instance isAdicComplete : IsAdicComplete (maximalIdeal R_123) R_123 where
  haus' f hf := by
    apply Subtype.ext
    ext k
    have := (smod_iff (k + 1) f 0).mp (hf (k + 1)) k (Nat.lt_succ_self k)
    simpa using this
  prec' f hf := by
    let L : PowerSeries ℂ := PowerSeries.mk fun k => coeff k (f (k + 1) : PowerSeries ℂ)
    have hL : L ∈ R_123 := by
      rw [mem_R_123, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact mem_R_123.mp (f 1).property
    refine ⟨⟨L, hL⟩, fun n => (smod_iff n _ _).mpr fun k hk => ?_⟩
    change coeff k (f n : PowerSeries ℂ) = coeff k L
    rw [PowerSeries.coeff_mk]
    exact ((smod_iff (k + 1) _ _).mp (hf (Nat.succ_le_of_lt hk)) k (Nat.lt_succ_self k)).symm

end R_123

/-- **`RING_000123` is complete local** (`PROP_000143`). -/
@[dart_ring_property]
theorem P_143_R_123 : P_143 R_123 := P_143_of_isAdicComplete R_123

end DartLean
