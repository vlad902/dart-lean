module

public import DartLean.Slop.Modules.Coherent
public import DartLean.Slop.ChainConditions.EventuallyKilledNotFG
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_212.Frohn
public import DartLean.Slop.Rings.R_212.ZeroDivisorPair

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000212` is not coherent (`PROP_000087`)

`ann(x₀)` is not finitely generated.  For each `M` the `K⟦t⟧`-point
`x_k ↦ 0`, `y_n ↦ 1 (n ≤ M)`, `y_n ↦ 1 + t (n > M)` kills `I` and reduces to the `Q`-point
mod `t`, so it extends to `ρ_M : R_212 → K⟦t⟧`.  An element `b/s` of `ann(x₀)` has `b ∈ Q`
(otherwise `b` is a nonzerodivisor, `R_212.mem_nonZeroDivisors_of_evQ_ne_zero`), so once `M`
exceeds the indices of the variables of `b`, `ρ_M(b) = evQ(b) = 0`.  But `y_{M+1} − 1 ∈ ann(x₀)`
and `ρ_M(y_{M+1} − 1) = t ≠ 0` (`not_fg_of_eventually_killed`).  Over a coherent ring
annihilators of elements are finitely generated. -/

namespace R_212

variable (prm : R_212.Param.{u})

/-- The `K⟦t⟧`-point at level `M`. -/
noncomputable def ptCoh (M : ℕ) : ℕ ⊕ ℕ → PowerSeries prm.K :=
  Sum.elim (fun _ => 0) (fun n => if n ≤ M then 1 else 1 + PowerSeries.X)

/-- Its limit: the `Q`-point, as constants. -/
noncomputable def ptCohLim : ℕ ⊕ ℕ → PowerSeries prm.K :=
  fun j => algebraMap prm.K (PowerSeries prm.K) (φ_212 prm j)

theorem ker_ptCoh (M : ℕ) : I_212 prm ≤ RingHom.ker (aeval (ptCoh prm M)).toRingHom := by
  rw [I_212, Ideal.span_le]
  rintro _ ⟨k, n, -, rfl⟩
  simp [ptCoh]

/-- `ρ_M` on `R₀`. -/
noncomputable def ρCohBase (M : ℕ) : R_212Base prm →+* PowerSeries prm.K :=
  Ideal.Quotient.lift (I_212 prm) (aeval (ptCoh prm M)).toRingHom
    fun _ ha => RingHom.mem_ker.mp (ker_ptCoh prm M ha)

theorem ρCohBase_π (M : ℕ) (F : R_212Poly prm) :
    ρCohBase prm M (π_212 prm F) = aeval (ptCoh prm M) F := rfl

theorem aeval_ptCohLim (F : R_212Poly prm) :
    aeval (ptCohLim prm) F = algebraMap prm.K (PowerSeries prm.K) (eval (φ_212 prm) F) := by
  have : (aeval (ptCohLim prm)).toRingHom
      = (algebraMap prm.K (PowerSeries prm.K)).comp (eval (φ_212 prm)) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun j => by simp [ptCohLim])
  exact RingHom.congr_fun this F

theorem constantCoeff_ρCohBase (M : ℕ) (f : R_212Base prm) :
    PowerSeries.constantCoeff (ρCohBase prm M f) = evQ_212 prm f := by
  obtain ⟨F, rfl⟩ := π_212_surjective prm f
  rw [ρCohBase_π, evQ_212_π]
  have : (PowerSeries.constantCoeff).comp (aeval (ptCoh prm M)).toRingHom
      = eval (φ_212 prm) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) (fun j => ?_)
    rcases j with k | n
    · simp [ptCoh, φ_212]
    · by_cases h : n ≤ M <;> simp [ptCoh, φ_212, h]
  exact RingHom.congr_fun this F

theorem isUnit_ρCohBase (M : ℕ) (s : S_212 prm) : IsUnit (ρCohBase prm M s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_ρCohBase]
  exact isUnit_iff_ne_zero.mpr (evQ_212_ne_zero_of_mem_S prm s.property)

/-- `ρ_M : R_212 → K⟦t⟧`. -/
noncomputable def ρCoh (M : ℕ) : R_212 prm →+* PowerSeries prm.K :=
  IsLocalization.lift (M := S_212 prm) (isUnit_ρCohBase prm M)

theorem ρCoh_algebraMap (M : ℕ) (f : R_212Base prm) :
    ρCoh prm M (algebraMap _ _ f) = ρCohBase prm M f :=
  IsLocalization.lift_eq _ f

theorem not_fg_ann : ¬ (leftAnnihilator
    ({algebraMap (R_212Base prm) (R_212 prm) (x_212 prm 0)} : Set (R_212 prm))).FG := by
  refine not_fg_of_eventually_killed _ (ρCoh prm) ?_
    (fun M => algebraMap (R_212Base prm) (R_212 prm) (y_212 prm (M + 1) - 1)) ?_ ?_
  · intro a ha
    rw [mem_leftAnnihilator_singleton] at ha
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S_212 prm) a
    have hspec := IsLocalization.mk'_spec (R_212 prm) b s
    -- `b x₀ = 0` in `R₀`
    have hbx : b * x_212 prm 0 = 0 := by
      apply algebraMap_injective prm
      rw [map_mul, map_zero, ← hspec, mul_comm (IsLocalization.mk' _ b s), mul_assoc, ha,
        mul_zero]
    have hbQ : evQ_212 prm b = 0 := by
      by_contra hne
      have hnzd := mem_nonZeroDivisors_of_evQ_ne_zero prm hne
      have hx : x_212 prm 0 = 0 := (mem_nonZeroDivisors_iff_left.mp hnzd) _ hbx
      exact x_zero_ne_zero prm (by rw [hx, map_zero])
    obtain ⟨B, rfl⟩ := π_212_surjective prm b
    obtain ⟨N, hN⟩ := exists_forall_aeval_eq (K := prm.K) (Sum.elim id id) (ptCoh prm)
      (ptCohLim prm) (fun M j hj => by
        rcases j with k | n
        · simp [ptCoh, ptCohLim, φ_212]
        · simp only [Sum.elim_inr, id] at hj
          simp [ptCoh, ptCohLim, φ_212, show n ≤ M by omega]) B
    refine ⟨N, fun M hM => ?_⟩
    have h1 := congrArg (ρCoh prm M) hspec
    rw [map_mul, ρCoh_algebraMap, ρCoh_algebraMap, ρCohBase_π, hN M hM, aeval_ptCohLim] at h1
    rw [evQ_212_π] at hbQ
    rw [hbQ, map_zero] at h1
    exact (isUnit_ρCohBase prm M s).mul_left_eq_zero.mp h1
  · intro M
    rw [mem_leftAnnihilator_singleton, ← map_mul, mul_comm,
      x_mul_y_sub_one prm (Nat.zero_le _), map_zero]
  · intro M
    rw [ρCoh_algebraMap]
    have : y_212 prm (M + 1) - 1 = π_212 prm (X (Sum.inr (M + 1)) - 1) := by
      rw [map_sub, map_one]; rfl
    rw [this, ρCohBase_π]
    simp [ptCoh, PowerSeries.X_ne_zero]

end R_212

/-- **`RING_000212` is not (left) coherent.** -/
@[dart_ring_property]
theorem not_P_87_left_R_212 (prm : R_212.Param.{u}) : ¬ P_87.left (R_212 prm) := fun h =>
  R_212.not_fg_ann prm (fg_leftAnnihilator_singleton_of_coherent h _)

end DartLean
