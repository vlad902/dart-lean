module

public import DartLean.Slop.Rings.R_100241.Def
public import DartLean.Slop.RingProperties.P_84.DuoSquareZeroCentral

@[expose] public section

/-! # Hand-written refutations for `P_84` (duo)

DaRT-unrecorded `MP_12`/`MP_14` cells.  If `R[X]` or `R⟦X⟧` is duo then every square-zero
element of `R` is central (`commute_of_sq_eq_zero_of_P_84_polynomial` / `…_powerSeries`); the
left duo ring `R_110 = k[x; σ]/(x²)` (as `(Dual k)ᵐᵒᵖ`) has the non-central square-zero `x`
(`exists_P_84_sq_zero_not_commute`). -/

namespace DartLean

@[dart_metaproperty]
theorem not_MP_14_P_84.{u} : ¬ MP_14.{u} P_84 := by
  intro hP
  obtain ⟨R, _, hR, a, b, ha, hab⟩ := exists_P_84_sq_zero_not_commute.{u}
  exact hab (commute_of_sq_eq_zero_of_P_84_powerSeries (hP hR) ha b)

open SkewSquareZero in
/-- **Adic completion — REFUTED.**  The fibre product `(ℕ → k[t]) ×_k k[x; φ]/(x²)` (sequences
eventually equal to the constant term of the `R_110`-type component) is left duo, but its
completion along `I = {(c, 0) : t ∣ cᵢ}` is not: `x̂ = lim ((t⁰, …, tⁿ⁻¹, 0, …), x)` and
`r = (a, a)` with `φ a ≠ a` admit no `ŝ` with `x̂ r = ŝ x̂`.  See
`DartLean/Slop/Rings/R_100241/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_84.{u} : ¬ MP_13.{u} P_84 := by
  intro h
  let prm : R_110.Param.{u} := R_110.Param.nonempty.some
  have hφ : ¬ Function.Surjective ⇑(SkewPolynomial.φ : R_110A prm →+* R_110A prm) := by
    rw [phi_powersMulSemiringAction]
    exact R_110.param_σ_not_surjective prm
  obtain ⟨a, ha⟩ : ∃ a : R_110A prm, SkewPolynomial.φ a ≠ a := by
    by_contra hc
    push Not at hc
    exact hφ fun y => ⟨y, hc y⟩
  exact R_100241.not_P_84_left_completion ha
    (h _ R_100241.I_ne_top R_100241.P_84_left_R)

end DartLean
