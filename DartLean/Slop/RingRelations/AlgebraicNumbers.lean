module

public import DartLean.Slop.Rings.R_18.Def
public import DartLean.Slop.Rings.R_33.FractionField
public import DartLean.Slop.Rings.R_123.Def

/-!
# Comparing the various models of "the field of algebraic numbers"

Three DART rings are (or contain, as a subring) the field of algebraic numbers:
`R_18 = AlgebraicClosure ℚ`, `A33 = algebraicClosure ℚ ℂ` (`DartLean/Slop/Rings/R_33/FractionField.lean`,
the fraction field of `R_33`), and `QBar = (algebraicClosure ℚ ℂ).toSubalgebra.toSubring`
(`DartLean/Slop/Rings/R_123/Def.lean`, the constant-term subring of `R_123`). This file relates
all three, for `RR_52`, `RR_101` and `RR_140`.
-/

@[expose] public section

namespace DartLean

noncomputable instance : Algebra ℚ R_18 := by unfold R_18; infer_instance

/-- `A33` and `R_18` are both algebraic closures of `ℚ` (`A33` via Mathlib's
`algebraicClosure.isAlgClosure`, an instance; `R_18 = AlgebraicClosure ℚ` by construction), hence
abstractly isomorphic by uniqueness of algebraic closures. -/
noncomputable def A33EquivR18 : A33 ≃ₐ[ℚ] R_18 :=
  IsAlgClosure.equiv ℚ A33 (AlgebraicClosure ℚ)

/-- `QBar` (a `Subring ℂ`) and `A33` (an `IntermediateField ℚ ℂ`) have the same underlying set of
complex numbers algebraic over `ℚ` (`mem_QBar`, `mem_algebraicClosure_iff`), so their coercions to
types are canonically (ring-)isomorphic. -/
noncomputable def QBarEquivA33 : QBar ≃+* A33 where
  toFun z := ⟨(z : ℂ), mem_algebraicClosure_iff.mpr (mem_QBar.mp z.property)⟩
  invFun z := ⟨(z : ℂ), mem_QBar.mpr (mem_algebraicClosure_iff.mp z.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- `QBar ≃+* R_18`, combining `QBarEquivA33` and `A33EquivR18`. -/
noncomputable def QBarEquivR18 : QBar ≃+* R_18 := QBarEquivA33.trans A33EquivR18.toRingEquiv

/-- The constant-series embedding `QBar →+* R_123`: a complex number algebraic over `ℚ` gives a
constant power series with algebraic (indeed the same) constant term. -/
noncomputable def constHom : QBar →+* R_123 where
  toFun q := ⟨PowerSeries.C (q : ℂ), mem_R_123.mpr (by simpa using mem_QBar.mp q.property)⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- The constant-coefficient projection `R_123 →+* QBar` (well-defined by `mem_R_123`/`mem_QBar`). -/
noncomputable def toQBar : R_123 →+* QBar :=
  RingHom.codRestrict ((PowerSeries.constantCoeff (R := ℂ)).comp R_123.subtype) QBar
    (fun f => mem_QBar.mpr (mem_R_123.mp f.property))

/-- `toQBar` is a left inverse of `constHom`: the constant coefficient of a constant series is
itself. -/
theorem toQBar_constHom (q : QBar) : toQBar (constHom q) = q := by
  ext
  simp [toQBar, constHom]

theorem constHom_injective : Function.Injective constHom :=
  Function.LeftInverse.injective toQBar_constHom

theorem toQBar_surjective : Function.Surjective toQBar :=
  Function.RightInverse.surjective toQBar_constHom

end DartLean
