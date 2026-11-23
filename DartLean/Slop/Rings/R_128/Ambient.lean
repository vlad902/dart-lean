module

public import DartLean.Slop.Rings.R_128.Def

@[expose] public section

namespace DartLean

open Polynomial

namespace R_128

/-! # `RING_000128` lives inside the polynomial ring `ℚ[z₀] ⊆ ℚ_[2]`

Every generator of `C = ℤ[2(z₀ − 1), {(z_i − 1)²}]` (`R_128.subringC`, the subring `RING_000128`
is the localization of) is a **`ℚ`-polynomial expression in
`z₀`**: `z_i = (z₀ − ∑_{j<i} 2^{n_j})/2^{n_i}` is an affine function of `z₀`
(`R_128.eq_partial`).  Hence `C = R_128.subringC prm ⊆ ℚ[z₀]`, and since `z₀` is transcendental
(`R_128.Param.transcendental`) the `ℚ`-subalgebra `ℚ[z₀]` is a *polynomial ring* in one variable.

This is the cheapest useful handle on Akizuki's ring: anything that fails in a polynomial ring —
in particular "`1 + (z₀ − 1)²` is invertible" — fails in `C`. -/

variable (prm : R_128.Param)

theorem coe_two_padic : (((2 : ℤ_[2]) : ℚ_[2])) = 2 := by norm_cast

/-- `z_r` viewed in the field `ℚ_[2]`. -/
noncomputable def zQ (prm : R_128.Param) (r : ℕ) : ℚ_[2] := ((z prm r : ℤ_[2]) : ℚ_[2])

/-- The `ℚ`-subalgebra `ℚ[z₀] ⊆ ℚ_[2]`. -/
noncomputable def polyAlg (prm : R_128.Param) : Subalgebra ℚ ℚ_[2] :=
  Algebra.adjoin ℚ {zQ prm 0}

theorem zQ_zero_mem_polyAlg : zQ prm 0 ∈ polyAlg prm :=
  Algebra.self_mem_adjoin_singleton ℚ _

/-- The partial sum `∑_{j<r} 2^{n_j}`, as a natural number. -/
noncomputable def partialSum (prm : R_128.Param) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, 2 ^ n prm j

theorem z_eq_partialSum (r : ℕ) :
    z prm 0 = (partialSum prm r : ℤ_[2]) + 2 ^ n prm r * z prm r := by
  have h := R_128.eq_partial prm.n_succ prm.n_zero r
  have hs : ((partialSum prm r : ℕ) : ℤ_[2]) = ∑ j ∈ Finset.range r, (2 : ℤ_[2]) ^ n prm j := by
    simp only [partialSum, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  rw [hs]
  exact h

/-- Each `z_r` is an affine function of `z₀` with rational coefficients, hence lies in `ℚ[z₀]`. -/
theorem zQ_mem_polyAlg (r : ℕ) : zQ prm r ∈ polyAlg prm := by
  have hz : zQ prm 0 = (partialSum prm r : ℚ_[2]) + (2 : ℚ_[2]) ^ n prm r * zQ prm r := by
    have h := congrArg (fun x : ℤ_[2] => ((x : ℚ_[2]))) (z_eq_partialSum prm r)
    simpa [zQ, coe_two_padic] using h
  have h2 : ((2 : ℚ_[2]) ^ n prm r) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcast : (algebraMap ℚ ℚ_[2]) ((2 : ℚ) ^ n prm r) = (2 : ℚ_[2]) ^ n prm r := by
    rw [map_pow, map_ofNat]
  have hcast2 : (algebraMap ℚ ℚ_[2]) ((partialSum prm r : ℚ)) = (partialSum prm r : ℚ_[2]) := by
    simp
  have hzr : zQ prm r =
      (algebraMap ℚ ℚ_[2]) (((2 : ℚ) ^ n prm r)⁻¹) *
        (zQ prm 0 - (algebraMap ℚ ℚ_[2]) ((partialSum prm r : ℚ))) := by
    rw [map_inv₀, hcast, hcast2, hz]
    field_simp
    ring
  rw [hzr]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.sub_mem _ (zQ_zero_mem_polyAlg prm) (Subalgebra.algebraMap_mem _ _))

/-- **`C ⊆ ℚ[z₀]`**: every element of Akizuki's subring is a `ℚ`-polynomial in `z₀`. -/
theorem coe_mem_polyAlg {x : ℤ_[2]} (hx : x ∈ subringC prm) : ((x : ℚ_[2])) ∈ polyAlg prm := by
  have hle : subringC prm ≤
      Subring.comap (PadicInt.Coe.ringHom (p := 2)) (polyAlg prm).toSubring := by
    rw [subringC, Subring.closure_le]
    rintro y (hy | ⟨i, rfl⟩)
    · simp only [Set.mem_singleton_iff] at hy
      subst hy
      change ((((2 : ℤ_[2]) * (z prm 0 - 1) : ℤ_[2]) : ℚ_[2])) ∈ polyAlg prm
      have he : ((((2 : ℤ_[2]) * (z prm 0 - 1) : ℤ_[2]) : ℚ_[2])) = 2 * (zQ prm 0 - 1) := by
        push_cast [zQ, coe_two_padic]
        ring
      rw [he]
      refine Subalgebra.mul_mem _ ?_
        (Subalgebra.sub_mem _ (zQ_zero_mem_polyAlg prm) (one_mem _))
      simp
    · change (((((z prm i - 1) ^ 2 : ℤ_[2])) : ℚ_[2])) ∈ polyAlg prm
      have he : (((((z prm i - 1) ^ 2 : ℤ_[2])) : ℚ_[2])) = (zQ prm i - 1) ^ 2 := by
        push_cast [zQ]
        ring
      rw [he]
      exact Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (zQ_mem_polyAlg prm i) (one_mem _)) 2
  exact hle hx

/-- `ℚ[z₀]` is the range of `aeval z₀`. -/
theorem exists_poly {y : ℚ_[2]} (hy : y ∈ polyAlg prm) : ∃ p : ℚ[X], aeval (zQ prm 0) p = y := by
  have h : y ∈ (aeval (zQ prm 0) : ℚ[X] →ₐ[ℚ] ℚ_[2]).range := by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval]
  exact h

/-- `aeval z₀` is injective, because `z₀` is transcendental over `ℚ`. -/
theorem aeval_injective : Function.Injective (aeval (zQ prm 0) : ℚ[X] →ₐ[ℚ] ℚ_[2]) :=
  transcendental_iff_injective.mp prm.transcendental

/-! ## `C` is not local

⚠ **These declarations are not about `R_128`, and none of them is a DaRT cell.**  `RING_000128`
is `R_128 = C_M`, which *is* local; `C = subringC prm`, the ring it localizes, is
not.  Deliberately **not** named as a non-locality fact about `R_128`: it is not a claim
about the ring `R_128` denotes and must not be scored as one.

The witness is `1 + (z₀ − 1)²`, i.e. `1` plus one of `C`'s generators.  Its complement
`1 − (1 + (z₀ − 1)²) = −(z₀ − 1)²` is a non-unit because `‖z₀ − 1‖ ≤ 1/4 < 1` in `ℤ_[2]`; and it
is itself a non-unit because `C ⊆ ℚ[z₀]` (`coe_mem_polyAlg`) is a polynomial ring, in which the
only units are the nonzero constants while `1 + (X − 1)²` has degree `2`.  Two complementary
non-units contradict locality. -/

/-- `1 + (z₀ − 1)² ∈ C`: one plus a generator of `C`. -/
theorem one_add_sq_mem : (1 : ℤ_[2]) + (z prm 0 - 1) ^ 2 ∈ subringC prm := by
  refine Subring.add_mem _ (one_mem _) ?_
  rw [subringC]
  exact Subring.subset_closure (Or.inr ⟨0, rfl⟩)

/-- `−(z₀ − 1)²` is a non-unit of `ℤ_[2]`: its norm is at most `1/16`. -/
theorem not_isUnit_neg_sq : ¬ IsUnit (-((z prm 0 - 1) ^ 2) : ℤ_[2]) := by
  intro hu
  have hn : ‖(-((z prm 0 - 1) ^ 2) : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp hu
  have hle : ‖(z prm 0 - 1 : ℤ_[2])‖ ≤ (4 : ℝ)⁻¹ := R_128.norm_sub_one_le prm.n_succ 0
  rw [norm_neg, norm_pow] at hn
  nlinarith [norm_nonneg (z prm 0 - 1 : ℤ_[2])]

/-- `1 + (z₀ − 1)²` is a non-unit of `C`: it is `aeval z₀` of the degree-`2` polynomial
`1 + (X − 1)²`, and `C ⊆ ℚ[z₀] ≅ ℚ[X]` has only degree-`0` units. -/
theorem not_isUnit_one_add_sq (a : subringC prm)
    (ha : (a : ℤ_[2]) = 1 + (z prm 0 - 1) ^ 2) : ¬ IsUnit a := by
  rintro ⟨u, hu⟩
  have hmul : (a : ℤ_[2]) * (((u⁻¹ : (subringC prm)ˣ) : subringC prm) : ℤ_[2]) = 1 := by
    have h1 : (a * ((u⁻¹ : (subringC prm)ˣ) : subringC prm)) = 1 := by
      rw [← hu]; exact u.mul_inv
    have h2 := congrArg (fun x : (subringC prm) => (x : ℤ_[2])) h1
    simpa using h2
  set b : ℤ_[2] := (((u⁻¹ : (subringC prm)ˣ) : subringC prm) : ℤ_[2]) with hb
  have hbmem : b ∈ subringC prm := ((u⁻¹ : (subringC prm)ˣ) : subringC prm).property
  have hQ : ((a : ℤ_[2]) : ℚ_[2]) * ((b : ℚ_[2])) = 1 := by
    have h := congrArg (fun x : ℤ_[2] => ((x : ℚ_[2]))) hmul
    push_cast at h
    simpa using h
  obtain ⟨q, hq⟩ := exists_poly prm (coe_mem_polyAlg prm hbmem)
  set P : ℚ[X] := 1 + (X - 1) ^ 2 with hP
  have hPa : aeval (zQ prm 0) P = ((a : ℤ_[2]) : ℚ_[2]) := by
    rw [ha, hP]
    simp only [map_add, map_one, map_pow, map_sub, aeval_X]
    push_cast [zQ]
    ring
  have hone : aeval (zQ prm 0) (P * q) = aeval (zQ prm 0) (1 : ℚ[X]) := by
    rw [map_mul, hPa, hq, map_one]
    exact hQ
  have hPq : P * q = 1 := aeval_injective prm hone
  have hunit : IsUnit P := IsUnit.of_mul_eq_one _ hPq
  have hdeg : P.degree = 0 := Polynomial.isUnit_iff_degree_eq_zero.mp hunit
  have h2 : P.degree = 2 := by rw [hP]; compute_degree!
  rw [h2] at hdeg
  exact absurd hdeg (by decide)

/-- **`C` is not a local ring.**  This is *not* a statement about `RING_000128`
(`R_128 = C_M`, which is local); see the section docstring. -/
theorem not_isLocalRing_subringC : ¬ IsLocalRing (subringC prm) := by
  intro h
  set a : subringC prm := ⟨1 + (z prm 0 - 1) ^ 2, one_add_sq_mem prm⟩ with ha
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with hu | hu
  · exact not_isUnit_one_add_sq prm a rfl hu
  · refine not_isUnit_neg_sq prm ?_
    have hval : ((1 - a : subringC prm) : ℤ_[2]) = -((z prm 0 - 1) ^ 2) := by simp [ha]
    rw [← hval]
    exact hu.map (subringC prm).subtype

end R_128

end DartLean
