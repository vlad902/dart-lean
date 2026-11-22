module

public import DartLean.Slop.Excellence.FieldExcellentP136
public import DartLean.Slop.Rings.R_202.Def
public import DartLean.Slop.RingProperties.P_166.Meta
public import DartLean.Slop.Rings.R_203.Properties
public import DartLean.Slop.RingProperties.P_27.Meta
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_196

@[expose] public section

/-! # `R_202`: ring-property facts

Proofs of `P_m` facts about `R_202` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000202` (`ℝ[x, y, z]/(x² + y² + z² − 1)`) does **not** have stable range 1
(`PROP_000027`, `false`), by DART's own `relationlogic.dl` route: `R_203 = M₃(R_202)` (`RR_196`)
lacks it (`not_P_27_R_203`), and stable range 1 passes to matrix rings (`MP_2_P_27`). -/
@[dart_ring_property]
theorem not_P_27_R_202 : ¬ P_27 R_202 := fun h =>
  not_P_27_R_203 (RR_196.left_of_MP_2 MP_2_P_27 h)

end

section

/-- `ℝ[X, Y, Z]/(X² + Y² + Z² − 1)` is excellent: a finitely generated algebra over a field
(`P_136_of_finiteType_field`). -/
@[dart_ring_property]
theorem P_136_R_202 : P_136 R_202 :=
  P_136_of_finiteType_field R_202 R_202_finiteType

end

section

open MvPolynomial

namespace R_202

/-- The substitution `x ↦ 0`, `y ↦ x̄`, `z ↦ ȳ` from `ℝ[x, y, z]` to the circle ring `R_91`. -/
noncomputable def toCircleAux : MvPolynomial (Fin 3) ℝ →+* R_91 :=
  MvPolynomial.eval₂Hom (π_91.comp C) ![0, π_91 (X 0), π_91 (X 1)]

theorem toCircleAux_f : toCircleAux f_202 = 0 := by
  have h : π_91 f_91 = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
  have h2 : toCircleAux f_202 = π_91 f_91 := by
    simp [toCircleAux, f_202, f_91]
  rw [h2, h]

/-- The restriction of the sphere to the plane `x = 0`: a surjection `R_202 ↠ R_91`. -/
noncomputable def toCircle : R_202 →+* R_91 :=
  Ideal.Quotient.lift I_202 toCircleAux fun a ha => by
    rw [I_202, Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul, toCircleAux_f, zero_mul]

theorem toCircle_π (p : MvPolynomial (Fin 3) ℝ) : toCircle (π_202 p) = toCircleAux p := rfl

theorem toCircle_surjective : Function.Surjective toCircle := by
  have hcomp : toCircleAux.comp (rename Fin.succ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ]
      MvPolynomial (Fin 3) ℝ).toRingHom = π_91 := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [toCircleAux]
    · fin_cases i <;> simp [toCircleAux]
  intro b
  obtain ⟨p, rfl⟩ := π_91_surjective b
  refine ⟨π_202 (rename Fin.succ p), ?_⟩
  have := congrArg (fun φ : MvPolynomial (Fin 2) ℝ →+* R_91 => φ p) hcomp
  rw [toCircle_π]
  simpa using this

end R_202

/-- `R_202` is not `h`-local: the nonzero prime `ker (R_202 ↠ R_91)` (it contains `x`) lies in two
maximal ideals, since the circle ring has the maximal ideals of the points `(0, 1)` and `(1, 0)`. -/
theorem not_isHLocal_R_202 : ¬ IsHLocal R_202 := by
  have hs01 : Function.Surjective ev01_91 := fun r => ⟨π_91 (C r), by simp⟩
  have hs10 : Function.Surjective ev10_91 := fun r => ⟨π_91 (C r), by simp⟩
  refine not_isHLocal_of_surjective (S := R_202) (B := R_91) R_202.toCircle
    R_202.toCircle_surjective (fun hbot => ?_)
    (RingHom.ker_isMaximal_of_surjective ev01_91 hs01)
    (RingHom.ker_isMaximal_of_surjective ev10_91 hs10) (fun h => ?_)
  · have hx : π_202 (X 0) ∈ RingHom.ker R_202.toCircle := by
      rw [RingHom.mem_ker, R_202.toCircle_π]
      simp [R_202.toCircleAux]
    rw [hbot, Ideal.mem_bot] at hx
    have := congrArg ev100_202 hx
    simp at this
  · have h1 : π_91 (X 0 - 1) ∈ RingHom.ker ev10_91 := by simp [RingHom.mem_ker]
    rw [← h] at h1
    simp [RingHom.mem_ker] at h1

/-- `PROP_000166` (`h`-local domain) fails for `RING_000202`: the ideal `(x)` lies in the maximal
ideals of the points `(0, ±cos t, sin t)`, infinitely many; two already suffice. -/
@[dart_ring_property]
theorem not_P_166_R_202 : ¬ P_166 R_202 := by
  rintro ⟨hcomm, hdom, hhl⟩
  exact not_isHLocal_R_202 hhl

end

end DartLean
