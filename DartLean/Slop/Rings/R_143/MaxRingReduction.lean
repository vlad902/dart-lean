module

public import DartLean.Slop.Rings.R_143.Radical
public import DartLean.Slop.Socle.MarkovMaxPI
public import DartLean.Slop.RingProperties.P_148.Meta
public import DartLean.Slop.RingTheorems.T_385
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.Socle.SemiArtinianSquareZero

@[expose] public section

namespace DartLean

variable (prm : R_143.Param)

open MulOpposite

/-! # `RING_000143` is a max ring on a side as soon as `R_142` is

`R_143 ↠ A × ℚ` (`A = R_142`) has square-zero kernel, which is T-nilpotent, so by the
Koifman/Markov reduction (`MarkovMaxPI.P_148_left_of_quotient_of_isLeftTNilpotent`) `R_143` is left
(right) max as soon as `A × ℚ` is, i.e. as soon as `A` is (`MP_5_P_148`; `ℚ` is semisimple,
`T_385`).  This is the reduction for triangular rings `[[A, N], [0, ℚ]]`. -/

namespace R_143

theorem isLeftTNilpotent_of_sqZero {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (hsq : ∀ a b, f a = 0 → f b = 0 → a * b = 0) : IsLeftTNilpotent (RingHom.ker f) := by
  refine isLeftTNilpotent_of_forall_ofFn fun g hg => ?_
  refine ⟨1, ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  exact hsq _ _ (hg 0) (hg 1)

/-- Left reduction: `R_143` is left max as soon as `R_142` is. -/
theorem P_148_left_of_R_142 (h : P_148.left R_142) : P_148.left (R_143 prm) := by
  have hprod : P_148.left (R_142 × ℚ) :=
    RingProperty.left_prod_of_MP_5 MP_5_P_148 h
      (T_385 (R := ℚ) (inferInstance : IsSemisimpleRing ℚ)).1
  refine MarkovMaxPI.P_148_left_of_quotient_of_isLeftTNilpotent (RingHom.ker (diagProj prm))
    (P_148.well_defined (RingHom.quotientKerEquivOfSurjective (diagProj_surjective prm)).symm hprod)
    (isLeftTNilpotent_of_sqZero (diagProj prm)
        fun a b ha hb => mul_eq_zero_of_fst_eq_zero prm ha hb)

/-- Right reduction: `R_143` is right max as soon as `R_142` is. -/
theorem P_148_right_of_R_142 (h : P_148.right R_142) : P_148.right (R_143 prm) := by
  have hprod : P_148.left (R_142ᵐᵒᵖ × ℚᵐᵒᵖ) :=
    RingProperty.left_prod_of_MP_5 MP_5_P_148 h
      (T_385 (R := ℚ) (inferInstance : IsSemisimpleRing ℚ)).2
  have hsurj : Function.Surjective (RingHom.op (diagProj prm)) := fun s =>
    ⟨op (TrivSqZeroExt.inl s.unop), rfl⟩
  refine MarkovMaxPI.P_148_left_of_quotient_of_isLeftTNilpotent
      (RingHom.ker (RingHom.op (diagProj prm)))
    (P_148.well_defined
      ((RingHom.quotientKerEquivOfSurjective hsurj).trans
        (SemiArtinianSqZero.prodOpEquiv R_142 ℚ)).symm hprod)
    (isLeftTNilpotent_of_sqZero (RingHom.op (diagProj prm)) fun a b ha hb => ?_)
  have ha' : a.unop.fst = 0 := by simpa using congrArg unop ha
  have hb' : b.unop.fst = 0 := by simpa using congrArg unop hb
  exact unop_injective (by simp [mul_eq_zero_of_fst_eq_zero prm hb' ha'])

end R_143

end DartLean
