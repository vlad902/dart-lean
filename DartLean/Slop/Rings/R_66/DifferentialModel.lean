module

public import DartLean.Slop.Rings.R_66.Def
public import DartLean.Slop.OreExtension.WeylAlgebraField

@[expose] public section

/-! # The differential polynomial model of the first rational Weyl algebra -/

namespace DartLean.R_66

open Polynomial

theorem commutator_Ymap (p : ℚ[X]) :
    x * Ymap p = Ymap p * x + Ymap (WeylK.dq ℚ p) := by
  have h := adx_Ymap p
  rw [adAlg_apply] at h
  exact eq_add_of_sub_eq' h

/-- Send the polynomial coefficient variable to `y` and the differential operator to `x`. -/
noncomputable def ofDifferentialModel : WeylK.A1 ℚ →+* R_66 :=
  DiffPoly.lift Ymap.toRingHom x commutator_Ymap

@[simp]
theorem ofDifferentialModel_C (p : ℚ[X]) :
    ofDifferentialModel (DiffPoly.C (WeylK.dq ℚ) p) = Ymap p :=
  DiffPoly.lift_C commutator_Ymap p

@[simp]
theorem ofDifferentialModel_X :
    ofDifferentialModel (DiffPoly.X (WeylK.dq ℚ)) = x :=
  DiffPoly.lift_X commutator_Ymap

theorem ofDifferentialModel_surjective : Function.Surjective ofDifferentialModel := by
  have hx : x ∈ ofDifferentialModel.range :=
    ⟨_, ofDifferentialModel_X⟩
  have hy : y ∈ ofDifferentialModel.range :=
    ⟨DiffPoly.C _ X, by rw [ofDifferentialModel_C, Ymap_X]⟩
  have hq (q : ℚ) : algebraMap ℚ R_66 q ∈ ofDifferentialModel.range :=
    ⟨DiffPoly.C _ (C q), by rw [ofDifferentialModel_C]; simp [Ymap]⟩
  intro r
  change r ∈ ofDifferentialModel.range
  have hr : r ∈ Submodule.span ℚ (Set.range fun p : ℕ × ℕ => y ^ p.1 * x ^ p.2) := by
    rw [span_monomials]
    trivial
  induction hr using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hz
    exact mul_mem (pow_mem hy i) (pow_mem hx j)
  | zero => exact zero_mem _
  | add z w _ _ hz hw => exact add_mem hz hw
  | smul q z _ hz =>
    rw [Algebra.smul_def]
    exact mul_mem (hq q) hz

/-- The presented first Weyl algebra and the differential polynomial model agree over `ℚ`. -/
noncomputable def differentialModelEquiv : WeylK.A1 ℚ ≃+* R_66 := by
  let : IsSimpleRing (WeylK.A1 ℚ) := WeylK.isSimpleRing ℚ
  exact RingEquiv.ofBijective ofDifferentialModel
    ⟨(IsSimpleRing.injective_ringHom_or_subsingleton_codomain
      ofDifferentialModel).resolve_right (not_subsingleton R_66), ofDifferentialModel_surjective⟩

end DartLean.R_66
