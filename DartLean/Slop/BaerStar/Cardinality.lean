module

public import DartLean.Slop.BaerStar.QuotientIso
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-! # Cardinality of the rank completion of a finite Baer C*-algebra -/

namespace DartLean.BaerStar.BaerDimData

open Cardinal UniformSpace

variable {A : Type*} [CStarAlgebra A] (H : BaerDimData A)

private theorem eq_zero_of_mul_proj_eq_zero {M : Set A}
    (hp : ∀ p ∈ M, IsStarProjection p) (ho : M.Pairwise (fun p q => p * q = 0))
    (hM : IsPSup M 1) {y : H.Hat} (hy : ∀ p : M, y * H.toHat p = 0) : y = 0 := by
  classical
  have hsum := H.dim.hasSum_set M 1 hp ho hM
  rw [H.dim.map_one] at hsum
  refine (H.hatRank_eq_zero_iff y).1 (le_antisymm ?_ (H.hatRank_nonneg y))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := (hsum.eventually_const_lt (show 1 - ε < 1 by linarith)).exists
  obtain ⟨hP, -, hD⟩ := H.dim.finset_sum hp ho hM.2.1 s
  have hyP : y * H.toHat (∑ p ∈ s, (p : A)) = 0 := by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun p _ => hy p
  have heq : y * H.toHat (1 - ∑ p ∈ s, (p : A)) = y := by
    rw [map_sub, map_one, mul_sub, mul_one, hyP, sub_zero]
  have h := H.hatRank_mul_le_right y (H.toHat (1 - ∑ p ∈ s, (p : A)))
  rw [heq, H.hatRank_toHat, H.rank_proj hP.one_sub, H.dim.one_sub hP, hD] at h
  linarith

/-- Complex scalars from the original C*-algebra remain central in the rank completion. -/
theorem commute_toHat_algebraMap (t : ℂ) (x : H.Hat) :
    Commute (H.toHat (algebraMap ℂ A t)) x := by
  change H.toHat (algebraMap ℂ A t) * x = x * H.toHat (algebraMap ℂ A t)
  induction x using Completion.induction_on with
  | hp =>
    have hk : Continuous (fun _ : H.Hat => H.toHat (algebraMap ℂ A t)) := continuous_const
    exact isClosed_eq (hk.mul continuous_id) (continuous_id.mul hk)
  | ih a =>
    rw [H.coe_eq_toHat, ← map_mul, ← map_mul, Algebra.commutes]

/-- Each completion element has a numerator and denominator in the original algebra,
with the denominator invertible in the completion. -/
theorem exists_fraction (x : H.Hat) :
    ∃ b c : A, ∃ u : H.Hatˣ, (u : H.Hat) = H.toHat c ∧ x * u = H.toHat b := by
  classical
  obtain ⟨M, hM, ho, hsup⟩ := H.exists_orthogonal_proj_of_isDenseLeftIdeal
    (H.isDenseLeftIdeal_dom x)
  have hp : ∀ p ∈ M, IsStarProjection p := fun p hp => (hM p hp).1
  have hsum := (H.dim.hasSum_set M 1 hp ho hsup).summable
  have : Countable M := by
    have hs := hsum.countable_support
    rw [show Function.support (fun p : M => H.dim.D p) = Set.univ from
      Set.eq_univ_of_forall fun p => (H.dim.pos (hp p p.property)
        (hM p p.property).2.2).ne'] at hs
    exact Set.countable_univ_iff.mp hs
  obtain ⟨f, hf⟩ := exists_injective_nat M
  choose a ha using fun p : M => (H.mem_dom.mp (hM p p.property).2.1)
  change ∀ p : M, x * H.toHat (p : A) = H.toHat (a p) at ha
  let w (p : M) : ℝ := (1 / 2 : ℝ) ^ f p / (1 + ‖(p : A)‖ + ‖a p‖)
  have hw (p : M) : 0 < w p := by dsimp [w]; positivity
  let t (p : M) : ℂ := w p
  have ht (p : M) : t p ≠ 0 := Complex.ofReal_ne_zero.mpr (hw p).ne'
  have hnorm (v : M → A) (hv : ∀ p, ‖v p‖ ≤ 1 + ‖(p : A)‖ + ‖a p‖) :
      Summable (fun p => t p • v p) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (f := fun p => (1 / 2 : ℝ) ^ f p) (fun _ => norm_nonneg _) (fun p => ?_) ?_
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw p).le]
      exact (mul_le_mul_of_nonneg_left (hv p) (hw p).le).trans (by
        dsimp [w]
        rw [div_mul_cancel₀ _ (by positivity)])
    · exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp_injective hf
  have hcS := hnorm (fun p => (p : A)) (fun p => by linarith [norm_nonneg (p : A), norm_nonneg (a p)])
  have hbS := hnorm a (fun p => by linarith [norm_nonneg (p : A), norm_nonneg (a p)])
  let c : A := ∑' p : M, t p • (p : A)
  let b : A := ∑' p : M, t p • a p
  have hcp (p : M) : c * p = t p • (p : A) := by
    dsimp only [c]
    rw [← hcS.tsum_mul_right, tsum_eq_single p]
    · rw [smul_mul_assoc, proj_mul_self (hp p p.property)]
    · intro q hqp
      rw [smul_mul_assoc, ho q.property p.property (fun h => hqp (Subtype.ext h)), smul_zero]
  have hap (q p : M) : a q * p = if q = p then a p else 0 := by
    apply H.toHat_injective
    rw [map_mul, ← ha q, mul_assoc, ← map_mul]
    split_ifs with h
    · subst q
      rw [proj_mul_self (hp p p.property), ha p]
    · rw [ho q.property p.property (fun e => h (Subtype.ext e)), map_zero, mul_zero]
  have hbp (p : M) : b * p = t p • a p := by
    dsimp only [b]
    rw [← hbS.tsum_mul_right, tsum_eq_single p]
    · simp [hap]
    · intro q hqp
      simp [hap, hqp]
  have hcstar : star c = c := by
    have h := hcS.hasSum.map (starL' ℝ : A ≃L[ℝ] A) (starL' ℝ : A ≃L[ℝ] A).continuous
    change HasSum (fun p : M => star (t p • (p : A))) (star c) at h
    refine h.unique (hcS.hasSum.congr_fun fun p => ?_)
    rw [star_smul, (hp p p.property).isSelfAdjoint]
    simp [t]
  let C := H.toHat c
  have hcancel (y : H.Hat) (hy : y * C = 0) : y = 0 := by
    apply H.eq_zero_of_mul_proj_eq_zero hp ho hsup
    intro p
    have h := congrArg (· * H.toHat (p : A)) hy
    rw [zero_mul, mul_assoc, ← map_mul, hcp, Algebra.smul_def, map_mul,
      ← mul_assoc, (H.commute_toHat_algebraMap (t p) y).eq.symm, mul_assoc] at h
    exact (IsUnit.map H.toHat (IsUnit.map (algebraMap ℂ A) (isUnit_iff_ne_zero.mpr (ht p)))).mul_left_cancel
      (h.trans (mul_zero _).symm)
  have hcancel' (y : H.Hat) (hy : C * y = 0) : y = 0 := by
    have h := congrArg star hy
    rw [star_mul, show star C = C from (H.star_toHat c).trans (congrArg H.toHat hcstar),
      star_zero] at h
    exact star_eq_zero.mp (hcancel _ h)
  obtain ⟨d, hd⟩ := H.isVonNeumannRegular_hat C
  have hcd : C * d = 1 := by
    have h := hcancel (1 - C * d) (by rw [sub_mul, one_mul, ← hd, sub_self])
    exact (sub_eq_zero.mp h).symm
  have hdc : d * C = 1 := by
    have h := hcancel' (1 - d * C) (by rw [mul_sub, mul_one, ← mul_assoc, ← hd, sub_self])
    exact (sub_eq_zero.mp h).symm
  refine ⟨b, c, ⟨C, d, hcd, hdc⟩, rfl, sub_eq_zero.mp ?_⟩
  apply H.eq_zero_of_mul_proj_eq_zero hp ho hsup
  intro p
  change (x * C - H.toHat b) * H.toHat (p : A) = 0
  rw [sub_mul, mul_assoc, ← map_mul, ← map_mul, hcp, hbp, Algebra.smul_def,
    Algebra.smul_def, map_mul, map_mul, ← mul_assoc,
    (H.commute_toHat_algebraMap (t p) x).eq.symm, mul_assoc, ha p, sub_self]

/-- A nontrivial finite Baer C*-algebra and its rank completion have the same cardinality. -/
theorem mk_hat [Nontrivial A] : #(H.Hat) = #A := by
  classical
  have : Infinite A := Infinite.of_injective _ (FaithfulSMul.algebraMap_injective ℂ A)
  have hA : ℵ₀ ≤ #A := aleph0_le_mk A
  let D := {bc : A × A // IsUnit (H.toHat bc.2)}
  let frac (bc : D) : H.Hat := H.toHat bc.val.1 * ↑(bc.property.unit⁻¹)
  have hfrac : Function.Surjective frac := by
    intro x
    obtain ⟨b, c, u, hu, hx⟩ := H.exists_fraction x
    have hc : IsUnit (H.toHat c) := hu ▸ u.isUnit
    have he : hc.unit = u := Units.ext (hc.unit_spec.trans hu.symm)
    refine ⟨⟨(b, c), hc⟩, ?_⟩
    change H.toHat b * ↑(hc.unit⁻¹) = x
    rw [he, ← hx, mul_assoc, Units.mul_inv, mul_one]
  refine le_antisymm ((mk_le_of_surjective hfrac).trans ?_) (mk_le_of_injective H.toHat_injective)
  calc
    #D ≤ #(A × A) := mk_subtype_le _
    _ = #A := by simp [mk_prod, mul_eq_self hA]

end DartLean.BaerStar.BaerDimData
