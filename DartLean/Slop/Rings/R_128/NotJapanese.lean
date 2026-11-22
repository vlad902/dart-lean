module

public import DartLean.Slop.CommutativeAlgebra.IntegralClosureTower
public import DartLean.Slop.Rings.R_128.P_64
public import DartLean.Slop.RingProperties.P_138.Def

@[expose] public section

namespace DartLean

/-! # `RING_000128` is not Japanese

Akizuki's example: Reid's Theorem (iv) is *"`B_m` is not finite as a `C_M`-module"* (Miles Reid,
*Akizuki's counterexample*, arXiv:alg-geom/9503017), i.e. the normalization of the
one-dimensional Noetherian local domain `R_128 = C_M` is not module-finite, so `C_M` is not
Japanese (N-2) already for `L = Frac C_M`, hence not universally Japanese.

The proof here does not follow Reid's (10)–(12); it feeds the `2`-adic tower

  `α_N = (Y₀ − k_N)/2^N = 2^{n_N − N}·Y_N   ∈ Frac C_M`,   `k_N = ∑_{j ≤ N} 2^{n_j} − 1 ∈ ℤ`,

into `not_module_finite_integralClosure_of_tower` (`DartLean/Slop/CommutativeAlgebra/IntegralClosureTower.lean`):

* each `α_N` is integral over `C_M`: `α_N² = 2^{2(n_N − N)}·Y_N²` with `Y_N² ∈ C` a generator;
* `α_N = 2^{n_{N+1} − N} + 2·α_{N+1}`, since `k_{N+1} − k_N = 2^{n_{N+1}}`;
* no `α_N` lies in `C_M`, since otherwise `Y₀ = 2^N α_N + k_N ∈ C_M`, contradicting Reid's
  Exercise 2 (`R_128.sub_one_not_mem_range`).

Here `Y₀ = z₀ − 1` is `x₀/2` with `x₀ = 2(z₀ − 1) ∈ C` (`R_128.xZero`). -/

namespace R_128

variable (prm : R_128.Param)

/-- `k_N = ∑_{j ≤ N} 2^{n_j} − 1`, so that `Y₀ = 2^{n_N} Y_N + k_N`. -/
noncomputable def kSeq (prm : R_128.Param) (N : ℕ) : ℤ := (partialSum prm (N + 1) : ℤ) - 1

theorem kSeq_succ (N : ℕ) : kSeq prm (N + 1) = kSeq prm N + 2 ^ n prm (N + 1) := by
  simp only [kSeq, partialSum, Finset.sum_range_succ (n := N + 1)]
  push_cast
  ring

/-- `q_N = 2^{2(n_N − N)}·Y_N² ∈ C_M`. -/
noncomputable def qSeq (prm : R_128.Param) (N : ℕ) : R_128 prm :=
  2 ^ (2 * (n prm N - N)) * algebraMap (subringC prm) (R_128 prm) ⟨Y prm N ^ 2, Y_sq_mem prm N⟩

/-- `(x₀ − 2k_N)² = 2^{2N+2}·q_N` in `C_M`. -/
theorem xZero_sub_sq (N : ℕ) :
    (xZero prm - 2 * (kSeq prm N : R_128 prm)) ^ 2 = 2 ^ (2 * N + 2) * qSeq prm N := by
  apply emb_injective prm
  have hN : N ≤ n prm N := by simpa [prm.n_zero] using le_n_sub prm 0 N
  have hpow : (2 : ℤ_[2]) ^ (2 * N + 2) * 2 ^ (2 * (n prm N - N))
      = 2 ^ n prm N * 2 ^ n prm N * 4 := by
    rw [← pow_add, show (4 : ℤ_[2]) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
    congr 1; omega
  simp only [qSeq, map_pow, map_mul, map_sub, emb_xZero, emb_algebraMap, map_ofNat, map_intCast]
  rw [Y_zero_eq_level prm N, kSeq]
  linear_combination (-Y prm N ^ 2) * hpow

variable {prm}

/-- The tower `α_N = (x₀ − 2k_N)/2^{N+1}` in `L = Frac C_M`. -/
noncomputable def alphaL (prm : R_128.Param) (N : ℕ) : FractionRing (R_128 prm) :=
  (algebraMap (R_128 prm) (FractionRing (R_128 prm)) (xZero prm) - 2 * (kSeq prm N : _))
    / 2 ^ (N + 1)

theorem two_ne_zero_L : (2 : FractionRing (R_128 prm)) ≠ 0 := by
  intro h
  have h' : algebraMap (R_128 prm) (FractionRing (R_128 prm)) 2 = 0 := by
    rw [map_ofNat]; exact h
  rw [IsFractionRing.to_map_eq_zero_iff] at h'
  have := congrArg (emb prm) h'
  rw [map_ofNat, map_zero] at this
  exact absurd this (by norm_num)

theorem alphaL_sq (N : ℕ) :
    alphaL prm N ^ 2 = algebraMap (R_128 prm) (FractionRing (R_128 prm)) (qSeq prm N) := by
  have h := congrArg (algebraMap (R_128 prm) (FractionRing (R_128 prm))) (xZero_sub_sq prm N)
  simp only [map_pow, map_mul, map_sub, map_ofNat, map_intCast] at h
  have h2 : (2 : FractionRing (R_128 prm)) ^ (N + 1) ≠ 0 := pow_ne_zero _ two_ne_zero_L
  rw [alphaL, div_pow, div_eq_iff (pow_ne_zero _ h2), h]
  ring

theorem alphaL_isIntegral (N : ℕ) : IsIntegral (R_128 prm) (alphaL prm N) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (qSeq prm N), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ two_ne_zero
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [alphaL_sq, sub_self]

theorem alphaL_step (N : ℕ) :
    alphaL prm N = algebraMap (R_128 prm) (FractionRing (R_128 prm)) (2 ^ (n prm (N + 1) - N))
      + algebraMap (R_128 prm) (FractionRing (R_128 prm)) 2 * alphaL prm (N + 1) := by
  have hN : N ≤ n prm (N + 1) := by
    have := le_n_sub prm 0 (N + 1)
    simp only [prm.n_zero, Nat.sub_zero, Nat.add_zero] at this
    omega
  have hp : (2 : FractionRing (R_128 prm)) ^ n prm (N + 1)
      = 2 ^ (n prm (N + 1) - N) * 2 ^ N := by
    rw [← pow_add]; congr 1; omega
  have hk : ((kSeq prm (N + 1) : ℤ) : FractionRing (R_128 prm))
      = (kSeq prm N : FractionRing (R_128 prm)) + 2 ^ n prm (N + 1) := by
    rw [kSeq_succ]; push_cast; ring
  have h2 : (2 : FractionRing (R_128 prm)) ^ (N + 1) ≠ 0 := pow_ne_zero _ two_ne_zero_L
  have h2' : (2 : FractionRing (R_128 prm)) ^ (N + 1 + 1) ≠ 0 := pow_ne_zero _ two_ne_zero_L
  simp only [alphaL, map_pow, map_ofNat]
  rw [hk, hp]
  field_simp
  ring

theorem alphaL_not_mem (N : ℕ) :
    alphaL prm N ∉ Set.range (algebraMap (R_128 prm) (FractionRing (R_128 prm))) := by
  rintro ⟨w, hw⟩
  have h2 : (2 : FractionRing (R_128 prm)) ^ (N + 1) ≠ 0 := pow_ne_zero _ two_ne_zero_L
  have hL : algebraMap (R_128 prm) (FractionRing (R_128 prm)) (xZero prm)
      = algebraMap (R_128 prm) (FractionRing (R_128 prm))
          (2 ^ (N + 1) * w + 2 * (kSeq prm N : R_128 prm)) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, hw, alphaL]
    field_simp
    ring
  have hR := IsFractionRing.injective (R_128 prm) (FractionRing (R_128 prm)) hL
  have hE := congrArg (emb prm) hR
  simp only [emb_xZero, map_add, map_mul, map_pow, map_ofNat, map_intCast] at hE
  refine sub_one_not_mem_range prm ⟨2 ^ N * w + (kSeq prm N : R_128 prm), ?_⟩
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ_[2]) ≠ 0) ?_
  rw [hE]
  simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast]
  ring

/-- **`C_M` is not Japanese**: its integral closure in its own fraction field is not a finite
`C_M`-module (Reid's Theorem (iv)). -/
theorem not_module_finite_integralClosure :
    ¬ Module.Finite (R_128 prm) (integralClosure (R_128 prm) (FractionRing (R_128 prm))) := by
  have : IsNoetherianRing (R_128 prm) := P_64_left_R_128 prm
  refine not_module_finite_integralClosure_of_tower (2 : R_128 prm) ?_ (alphaL prm)
    (fun N => 2 ^ (n prm (N + 1) - N)) alphaL_isIntegral alphaL_step alphaL_not_mem
  rw [maximalIdeal_eq_span]
  exact Ideal.subset_span (by simp)

end R_128

/-- **`RING_000128` is not Japanese (N-2)**: `L = Frac C_M` already witnesses it. -/
theorem not_isJapanese_R_128 (prm : R_128.Param) : ¬ P138.IsJapanese (R_128 prm) := by
  intro hJ
  exact R_128.not_module_finite_integralClosure
    (hJ (FractionRing (R_128 prm)) inferInstance)

end DartLean
