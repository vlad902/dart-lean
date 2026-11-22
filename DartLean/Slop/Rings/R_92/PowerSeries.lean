module

public import DartLean.Slop.Completion.AdicCompletionSection
public import DartLean.Slop.Rings.R_92.Def
public import Mathlib.RingTheory.Henselian

@[expose] public section

namespace DartLean

/-! # `RING_000092 ≅ R_91⟦T⟧`

`R_92 = ℝ[x, y]^∧_(f)` with `f = x² + y² − 1`, and `R_91 = ℝ[x, y]/(f)`.  The completion splits:

**The square root.**  In `R_91⟦T⟧` the element `1 + T` has a square root `s`.  Classically this is
the binomial series `∑_k C(1/2, k) Tᵏ`; here it is produced by Hensel's lemma, since `R_91⟦T⟧` is
`(T)`-adically complete (`PowerSeries.instIsAdicCompleteSpanSingletonX`), hence Henselian at `(T)`,
and `Z² − (1 + T)` has the approximate root `Z = 1` with derivative `2`, a unit because `R_91` is
an `ℝ`-algebra.  (`s` is normalized by `s ≡ 1 mod (T)`, i.e. `constantCoeff s = 1`.)

**The section.**  Put `u = x̄·s`, `v = ȳ·s`.  Then `u² + v² = (x̄² + ȳ²)s² = 1 + T`, so the
`ℝ`-algebra map `ψ : ℝ[x, y] → R_91⟦T⟧`, `x ↦ u`, `y ↦ v`, sends `f ↦ T`, and
`constantCoeff ∘ ψ = π_91` (because `constantCoeff s = 1`).  That is exactly the input of
`DartLean.AdicCompletionSection.equiv`, which then gives

  `R_92 = AdicCompletion (f) ℝ[x, y] ≃+* R_91⟦T⟧`.

Consequences (all three were open cells of DART's `RING_000092` row):

* `R_92_krullDim_eq : ringClassicalKrullDim R_92 = 2` (`DIM_000001`, `Dimension.lean`), via
  `PowerSeries.ringKrullDim_of_isNoetherianRing` and `R_91_krullDim_eq`;
* `P_116_R_92` — `R_92` is a **regular** ring, via `PowerSeries.isRegularRing_of_isRegularRing`
  and `R_91_isRegularRing` (`DartLean/Slop/Rings/R_92/Properties.lean`);
* `not_P_114_R_92` — `R_92` is **not a UFD** (`DartLean/Slop/Rings/R_92/Properties.lean`).
-/

open scoped nonZeroDivisors

/-! ### A square root of `1 + T` in `R_91⟦T⟧` -/

/-- `2` is a unit of `R_91⟦T⟧` (it is the image of the unit `2 : ℝ`). -/
theorem isUnit_two_powerSeries_R_91 : IsUnit (2 : PowerSeries R_91) := by
  have h : IsUnit ((2 : ℝ)) := isUnit_iff_ne_zero.mpr two_ne_zero
  have h1 : IsUnit ((2 : MvPolynomial (Fin 2) ℝ)) := by
    simpa [map_ofNat] using h.map (MvPolynomial.C (σ := Fin 2))
  have h2 : IsUnit ((2 : R_91)) := by simpa [map_ofNat] using h1.map π_91
  simpa [map_ofNat] using h2.map (PowerSeries.C (R := R_91))

/-- The monic polynomial `Z² − (1 + T)` over `R_91⟦T⟧`. -/
noncomputable def sqrtPoly : Polynomial (PowerSeries R_91) :=
  Polynomial.X ^ 2 - Polynomial.C (1 + PowerSeries.X)

theorem sqrtPoly_monic : sqrtPoly.Monic :=
  Polynomial.monic_X_pow_sub_C _ two_ne_zero

/-- **A square root of `1 + T`.**  Hensel's lemma at the ideal `(T)` of the `(T)`-adically
complete ring `R_91⟦T⟧`, with approximate root `1` and derivative `2`. -/
theorem exists_sqrt_one_add_X :
    ∃ s : PowerSeries R_91, s ^ 2 = 1 + PowerSeries.X ∧
      PowerSeries.constantCoeff (R := R_91) s = 1 := by
  have hmem : sqrtPoly.eval 1 ∈ Ideal.span {(PowerSeries.X : PowerSeries R_91)} := by
    have hev : sqrtPoly.eval 1 = -PowerSeries.X := by simp [sqrtPoly]
    rw [hev]
    exact neg_mem (Ideal.mem_span_singleton_self _)
  have hderiv : IsUnit (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R_91)})
      (Polynomial.derivative sqrtPoly |>.eval 1)) := by
    have h1 : (Polynomial.derivative sqrtPoly).eval 1 = 2 := by
      simp [sqrtPoly]; ring
    rw [h1]
    exact isUnit_two_powerSeries_R_91.map _
  obtain ⟨s, hroot, hs1⟩ := HenselianRing.is_henselian sqrtPoly sqrtPoly_monic 1 hmem hderiv
  refine ⟨s, ?_, ?_⟩
  · have := hroot
    rw [Polynomial.IsRoot, sqrtPoly] at this
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at this
    linear_combination this
  · have : s - 1 ∈ RingHom.ker (PowerSeries.constantCoeff (R := R_91)) := by
      rw [ker_constantCoeff_powerSeries]; exact hs1
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
    exact this

/-- The chosen square root of `1 + T`. -/
noncomputable def s_92 : PowerSeries R_91 := exists_sqrt_one_add_X.choose

theorem s_92_sq : s_92 ^ 2 = 1 + PowerSeries.X := exists_sqrt_one_add_X.choose_spec.1

theorem s_92_constantCoeff : PowerSeries.constantCoeff (R := R_91) s_92 = 1 :=
  exists_sqrt_one_add_X.choose_spec.2

/-! ### The section `ψ : ℝ[x, y] → R_91⟦T⟧` -/

/-- `u = x̄·s`. -/
noncomputable def u_92 : PowerSeries R_91 :=
  PowerSeries.C (π_91 (MvPolynomial.X 0)) * s_92

/-- `v = ȳ·s`. -/
noncomputable def v_92 : PowerSeries R_91 :=
  PowerSeries.C (π_91 (MvPolynomial.X 1)) * s_92

theorem π_91_f_91 : π_91 f_91 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f_91)

theorem circle_relation :
    π_91 (MvPolynomial.X 0) ^ 2 + π_91 (MvPolynomial.X 1) ^ 2 = 1 := by
  have h := π_91_f_91
  rw [f_91] at h
  simp only [map_sub, map_add, map_pow, map_one] at h
  linear_combination h

theorem u_sq_add_v_sq : u_92 ^ 2 + v_92 ^ 2 = 1 + PowerSeries.X := by
  have h : u_92 ^ 2 + v_92 ^ 2 =
      PowerSeries.C (π_91 (MvPolynomial.X 0) ^ 2 + π_91 (MvPolynomial.X 1) ^ 2) * s_92 ^ 2 := by
    rw [u_92, v_92, map_add, map_pow, map_pow]; ring
  rw [h, circle_relation, s_92_sq, map_one, one_mul]

/-- The `ℝ`-algebra map `ψ : ℝ[x, y] → R_91⟦T⟧`, `x ↦ u`, `y ↦ v`. -/
noncomputable def ψ_92 : MvPolynomial (Fin 2) ℝ →+* PowerSeries R_91 :=
  MvPolynomial.eval₂Hom
    ((PowerSeries.C (R := R_91)).comp (π_91.comp (MvPolynomial.C (σ := Fin 2))))
    ![u_92, v_92]

@[simp] theorem ψ_92_X (i : Fin 2) : ψ_92 (MvPolynomial.X i) = ![u_92, v_92] i := by
  simp [ψ_92]

@[simp] theorem ψ_92_C (r : ℝ) :
    ψ_92 (MvPolynomial.C r) = PowerSeries.C (π_91 (MvPolynomial.C r)) := by
  simp [ψ_92]

theorem ψ_92_f_91 : ψ_92 f_91 = PowerSeries.X := by
  rw [f_91]
  simp only [map_sub, map_add, map_pow, map_one, ψ_92_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [u_sq_add_v_sq]
  ring

theorem constantCoeff_comp_ψ_92 :
    (PowerSeries.constantCoeff (R := R_91)).comp ψ_92 = π_91 := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · simp
  · fin_cases i <;>
      simp [u_92, v_92, s_92_constantCoeff]

theorem constantCoeff_ψ_92 (p : MvPolynomial (Fin 2) ℝ) :
    PowerSeries.constantCoeff (R := R_91) (ψ_92 p) = π_91 p :=
  congrArg (fun h : MvPolynomial (Fin 2) ℝ →+* R_91 ↦ h p) constantCoeff_comp_ψ_92

/-! ### The isomorphism -/

/-- **`R_92 ≅ R_91⟦T⟧`.** -/
noncomputable def R_92_equivPowerSeries : R_92 ≃+* PowerSeries R_91 :=
  AdicCompletionSection.equiv (φ := ψ_92) (f := f_91) ψ_92_f_91
    (fun b ↦ by
      obtain ⟨p, hp⟩ := π_91_surjective b
      exact ⟨p, by rw [constantCoeff_ψ_92, hp]⟩)
    (fun a ha ↦ by
      rw [constantCoeff_ψ_92] at ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp ha)

end DartLean
