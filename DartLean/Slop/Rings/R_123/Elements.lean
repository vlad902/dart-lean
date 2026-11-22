module

public import DartLean.Slop.Polynomial.RatFuncOrder
public import DartLean.Slop.Rings.R_123.Def

@[expose] public section

open PowerSeries

namespace DartLean

/-! # A transcendental scalar and two incomparable principal ideals of `RING_000123`

`R = ℚ̄ + X ℂ⟦X⟧` is *not* a chain ring: for `c ∈ ℂ` transcendental over `ℚ`, the elements
`X` and `cX` of `R` divide each other in `ℂ⟦X⟧` but not in `R`, because the quotients `c`
and `c⁻¹` are not algebraic over `ℚ`.  This is the common engine behind `PROP_000154`
(uniserial domain, **lacks**) and `PROP_000130` (Krull domain, **lacks**). -/

/-- A complex number transcendental over `ℚ`: Liouville's constant `∑ₙ 2⁻ⁿ!`. -/
noncomputable def cTrans : ℂ := (liouvilleTwo : ℝ)

theorem cTrans_transcendental : Transcendental ℚ cTrans := by
  rintro ⟨p, hp0, hp⟩
  refine transcendental_liouvilleTwo ⟨p, hp0, ?_⟩
  have hcomp : (Complex.ofRealHom.comp (algebraMap ℚ ℝ)) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
  have hev := Polynomial.hom_eval₂ p (algebraMap ℚ ℝ) Complex.ofRealHom liouvilleTwo
  rw [hcomp] at hev
  rw [Polynomial.aeval_def] at hp ⊢
  have : Complex.ofRealHom (Polynomial.eval₂ (algebraMap ℚ ℝ) liouvilleTwo p) = 0 := by
    rw [hev]; exact hp
  simpa using this

theorem cTrans_notMem_QBar : cTrans ∉ QBar := fun h ↦ cTrans_transcendental (mem_QBar.mp h)

theorem cTrans_ne_zero : cTrans ≠ 0 := by
  intro h
  exact cTrans_notMem_QBar (h ▸ QBar.zero_mem)

/-- `cX ∈ R`: its constant term is `0`. -/
theorem cX_mem : (PowerSeries.C cTrans * X : PowerSeries ℂ) ∈ R_123 :=
  mem_R_123_of_constantCoeff_eq_zero (by simp)

/-- `c·X`, as an element of `R = ℚ̄ + X ℂ⟦X⟧`. -/
noncomputable def cx_123 : R_123 := ⟨PowerSeries.C cTrans * X, cX_mem⟩

theorem cx_123_ne_zero : cx_123 ≠ 0 := by
  intro h
  have h' : (PowerSeries.C cTrans * X : PowerSeries ℂ) = 0 := congrArg Subtype.val h
  have := mul_ne_zero (a := (PowerSeries.C cTrans : PowerSeries ℂ)) (b := X)
    (by simpa using cTrans_ne_zero) PowerSeries.X_ne_zero
  exact this h'

/-- `X ∤ cX` in `R`: the quotient would be the constant `c`, which is not algebraic over `ℚ`. -/
theorem not_x_dvd_cx : ¬ (x_123 ∣ cx_123) := by
  rintro ⟨r, hr⟩
  have hr' : (X : PowerSeries ℂ) * (r : PowerSeries ℂ) = PowerSeries.C cTrans * X :=
    (congrArg Subtype.val hr).symm
  have hX : (X : PowerSeries ℂ) ≠ 0 := PowerSeries.X_ne_zero
  have hrc : (r : PowerSeries ℂ) = PowerSeries.C cTrans := by
    refine mul_left_cancel₀ hX ?_
    rw [hr']; ring
  have := mem_R_123.mp r.property
  rw [hrc] at this
  simp only [PowerSeries.constantCoeff_C] at this
  exact cTrans_transcendental this

/-- `cX ∤ X` in `R`: the quotient would be the constant `c⁻¹`, and `ℚ̄` is closed under
inverses, so `c⁻¹` algebraic would force `c` algebraic. -/
theorem not_cx_dvd_x : ¬ (cx_123 ∣ x_123) := by
  rintro ⟨r, hr⟩
  have hr' : (PowerSeries.C cTrans * X : PowerSeries ℂ) * (r : PowerSeries ℂ) = X :=
    (congrArg Subtype.val hr).symm
  have hX : (X : PowerSeries ℂ) ≠ 0 := PowerSeries.X_ne_zero
  have hrc : PowerSeries.C cTrans * (r : PowerSeries ℂ) = 1 := by
    refine mul_left_cancel₀ hX ?_
    rw [mul_one]
    calc (X : PowerSeries ℂ) * (PowerSeries.C cTrans * (r : PowerSeries ℂ))
        = (PowerSeries.C cTrans * X) * (r : PowerSeries ℂ) := by ring
      _ = X := hr'
  have hcc : cTrans * constantCoeff (r : PowerSeries ℂ) = 1 := by
    have := congrArg (PowerSeries.constantCoeff (R := ℂ)) hrc
    simpa using this
  have halg : IsAlgebraic ℚ (constantCoeff (r : PowerSeries ℂ)) := mem_R_123.mp r.property
  have hinv : cTrans = (constantCoeff (r : PowerSeries ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_left hcc
  exact cTrans_notMem_QBar (hinv ▸ QBar_inv_mem (mem_QBar.mpr halg))

end DartLean
