module

public import DartLean.Slop.Rings.R_28.ParamWA
public import DartLean.Slop.OreExtension.DiffPolyMatrix
public import Mathlib.RingTheory.SimpleRing.Matrix

@[expose] public section

namespace DartLean

universe u

/-! # The member WMA: `k = M₂(A₁(ℚ(t)))` with entrywise `d/dt`

`k` is simple (matrices over the simple ring `A₁(ℚ(t))`), of characteristic `0`, and the entrywise
derivation is non-inner because it moves the central scalar `t`.  By `DiffPoly.matrixEquiv`,
`R_28 paramWMA ≃+* M₂(R_28 paramWA)`. -/

/-- **WMA** `= (M₂(A₁(ℚ(t))), entrywise d/dt)`. -/
noncomputable def R_28.paramWMA : R_28.Param.{u} where
  k := Matrix (Fin 2) (Fin 2) R_28.paramWA.{u}.k
  simple := inferInstance
  charZero :=
    (RingHom.charZero_iff (ϕ := Matrix.scalar (Fin 2)) (fun _ _ h => Matrix.scalar_inj.mp h)).mp
      R_28.paramWA.{u}.charZero
  d := R_28.paramWA.{u}.d.matrix
  not_inner := by
    rintro ⟨e, he⟩
    let t : R_28.paramWA.{u}.k :=
      DiffPoly.C (WeylK.dq R_28.Wit.{u}) (_root_.Polynomial.C (ULift.up RatFunc.X))
    have hDt : R_28.paramWA.{u}.d t = 1 := by
      change WeylK.weylD R_28.witDeriv.{u} t = 1
      rw [WeylK.weylD_C, WeylK.polyD_C, R_28.witDeriv_X, map_one, map_one]
    have hcomm : Commute (Matrix.scalar (Fin 2) t) e :=
      Matrix.scalar_commute t (fun r => (WeylK.C_C_central _ r).symm) e
    have h := congrFun (congrFun (he (Matrix.scalar (Fin 2) t)) 0) 0
    rw [hcomm.eq, sub_self, RingDerivation.matrix_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, hDt] at h
    exact one_ne_zero h

/-- `R_28 paramWMA ≃+* M₂(R_28 paramWA)`. -/
noncomputable def R_28.equivWMA :
    R_28 R_28.paramWMA.{u} ≃+* Matrix (Fin 2) (Fin 2) (R_28 R_28.paramWA.{u}) :=
  DiffPoly.matrixEquiv R_28.paramWA.{u}.d

/-- **WMA is involutive**: conjugate transpose over the involution of WA. -/
theorem P_163_R_28_paramWMA : P_163 (R_28 R_28.paramWMA.{u}) := by
  obtain ⟨st⟩ := P_163_R_28_paramWA.{u}
  exact P_163.well_defined R_28.equivWMA.{u}.symm ⟨inferInstance⟩

end DartLean
