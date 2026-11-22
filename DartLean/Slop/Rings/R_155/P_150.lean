module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Rings.R_155.Taylor
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import DartLean.Slop.Rings.R_155.P_87

@[expose] public section

namespace DartLean

open Filter Topology Polynomial
open scoped ContDiff

/-! # `RING_000155` is Henselian (`PROP_000150`)

Let `f = ∑ cᵢ Tⁱ ∈ R[T]` and `a₀ ∈ R` with `f(a₀) ∈ 𝔪`, `f'(a₀)` a unit.  With smooth
representatives `gᵢ` of `cᵢ` and `h` of `a₀`, the function `F(x, t) = ∑ gᵢ(x) tⁱ` is smooth near
`u = (0, h(0))`, `F(u) = f(a₀)(0) = 0` and `∂F/∂t(u) = f'(a₀)(0) ≠ 0`.  The smooth implicit
function theorem (`ContDiffAt.implicitFunction`) gives `ψ` with `ψ(0) = h(0)` and
`F(x, ψ(x)) = 0` near `0`; `ψ` is smooth near `0` (`smoothNear_of_implicit`: at each nearby point
the implicit function theorem applies again, and local uniqueness identifies its solution with
`ψ`).  The germ of `ψ` is a root of `f` congruent to `a₀` modulo `𝔪`.

Evaluation at `0` is the ring map `ev0 = constantCoeff ∘ taylor`, and `𝔪 = ker ev0`. -/

namespace R_155

open R_155

/-- Evaluation at `0`. -/
noncomputable def ev0 : R_155 →+* ℝ := PowerSeries.constantCoeff.comp taylor

theorem ev0_eq {x : R_155} {f : ℝ → ℝ} (hx : gv x = ↑f) : ev0 x = f 0 :=
  constantCoeff_taylor hx

theorem eq_gmk_rep (x : R_155) : x = gmk (rep x) (rep_smooth x) :=
  Subtype.ext (coe_rep x)

theorem mem_maximalIdeal_iff (x : R_155) : x ∈ IsLocalRing.maximalIdeal R_155 ↔ ev0 x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hx
    by_contra h0
    rw [ev0_eq (coe_rep x)] at h0
    exact hx (eq_gmk_rep x ▸ isUnit_gmk_of_ne_zero (rep_smooth x) h0)
  · intro h0 hu
    exact (hu.map ev0).ne_zero h0

/-- A real linear endomorphism of `ℝ` not killing `1` is invertible. -/
theorem isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.ext_ring ?_) (ContinuousLinearMap.ext_ring ?_)
  · have hL : L (L 1)⁻¹ = (L 1)⁻¹ * L 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    rw [hL]
    exact inv_mul_cancel₀ h
  · simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    exact inv_mul_cancel₀ h

/-- **Implicit functions of smooth equations are smooth near the base point.**  If `F` is smooth
with `∂F/∂t` invertible near `(x₀, ψ x₀)`, `ψ` is continuous near `x₀` and `F (x, ψ x) = c` near
`x₀`, then `ψ` is smooth near `x₀`: at each nearby `x₁` the implicit function theorem gives a
smooth local solution, which agrees with `ψ` near `x₁` by local uniqueness and continuity. -/
theorem smoothNear_of_implicit {F : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {x₀ c : ℝ}
    (hF : ∀ᶠ p in 𝓝 (x₀, ψ x₀),
      ContDiffAt ℝ ∞ F p ∧ (fderiv ℝ F p ∘L .inr ℝ ℝ ℝ).IsInvertible)
    (hψ : ∀ᶠ x in 𝓝 x₀, ContinuousAt ψ x) (heq : ∀ᶠ x in 𝓝 x₀, F (x, ψ x) = c) :
    ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ ψ x := by
  have hT : Tendsto (fun x => (x, ψ x)) (𝓝 x₀) (𝓝 (x₀, ψ x₀)) :=
    (continuousAt_id.prodMk hψ.self_of_nhds).tendsto
  filter_upwards [hT.eventually hF, hψ, heq.eventually_nhds] with x₁ ⟨hc1, hi1⟩ hψ1 heq1
  have hpn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have huniq := hc1.eventually_apply_eq_iff_implicitFunction hpn hi1
  have hT1 : Tendsto (fun x => (x, ψ x)) (𝓝 x₁) (𝓝 (x₁, ψ x₁)) :=
    (continuousAt_id.prodMk hψ1).tendsto
  have hloc : ψ =ᶠ[𝓝 x₁] hc1.implicitFunction hpn hi1 := by
    filter_upwards [hT1.eventually huniq, heq1] with y hy hFy
    exact ((hy.mp (hFy.trans heq1.self_of_nhds.symm))).symm
  exact (hc1.contDiffAt_implicitFunction hpn hi1).congr_of_eventuallyEq hloc

/-- The germ map as a ring hom. -/
noncomputable abbrev gvHom : R_155 →+* Germ (𝓝 (0 : ℝ)) ℝ := germSmooth.subtype

theorem gvHom_apply (x : R_155) : gvHom x = gv x := rfl

end R_155

open R_155 R_155 in
/-- **`RING_000155` is a Henselian local ring.** -/
@[dart_ring_property]
theorem P_150_R_155 : P_150 R_155 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  refine { (inferInstance : IsLocalRing R_155) with is_henselian := ?_ }
  intro f _ a₀ hf0 hf1
  rw [mem_maximalIdeal_iff] at hf0
  set N := f.natDegree + 1 with hN
  set g : ℕ → ℝ → ℝ := fun i => rep (f.coeff i) with hg
  set h := rep a₀ with hh
  set F : ℝ × ℝ → ℝ := fun p => ∑ i ∈ Finset.range N, g i p.1 * p.2 ^ i with hF
  set u : ℝ × ℝ := (0, h 0) with hu
  set P : ℝ[X] := f.map ev0 with hP
  have hPdeg : P.natDegree < N := lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _)
  have hFP : ∀ t, F (0, t) = P.eval t := by
    intro t
    rw [eval_eq_sum_range' hPdeg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP, coeff_map, ev0_eq (coe_rep _)]
  have hev0a : ev0 a₀ = h 0 := ev0_eq (coe_rep a₀)
  have hFu : F u = 0 := by
    rw [hu, hFP, hP, eval_map, ← hev0a, eval₂_hom, hf0]
  have hFev : ∀ᶠ p in 𝓝 u, ContDiffAt ℝ ∞ F p := by
    have hg : ∀ᶠ p in 𝓝 u, ∀ i ∈ Finset.range N, ContDiffAt ℝ ∞ (g i) p.1 :=
      (Filter.eventually_all_finset _).mpr fun i _ =>
        (continuousAt_fst (p := u)).tendsto.eventually (rep_smooth _)
    filter_upwards [hg] with p hp
    exact ContDiffAt.sum fun i hi => ((hp i hi).comp p contDiffAt_fst).mul (contDiffAt_snd.pow i)
  have hcd : ContDiffAt ℝ ∞ F u := hFev.self_of_nhds
  have hpn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set d := P.derivative.eval (h 0) with hd
  have hd0 : d ≠ 0 := by
    rw [hd, hP, derivative_map, eval_map, ← hev0a, eval₂_hom]
    exact (hf1.map ev0).ne_zero
  set L := fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ with hL
  have hL1 : L 1 = d := by
    have h1 : HasFDerivAt (fun t => F (u.1, t)) L u.2 :=
      ((hcd.differentiableAt (by simp)).hasFDerivAt).comp u.2
        (hasFDerivAt_prodMk_right u.1 u.2)
    have h2 : HasDerivAt (fun t => F (u.1, t)) d u.2 := by
      have : (fun t => F (u.1, t)) = fun t => P.eval t := funext fun t => hFP t
      rw [this]
      exact P.hasDerivAt _
    exact (hasFDerivAt_iff_hasDerivAt.mp h1).unique h2
  have hinv : L.IsInvertible := isInvertible_of_apply_one_ne_zero (hL1 ▸ hd0)
  -- `∂F/∂t` stays invertible near `u`
  have hinvev : ∀ᶠ p in 𝓝 u, (fderiv ℝ F p ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    have hcont : ContinuousAt (fun p => fderiv ℝ F p ((0 : ℝ), (1 : ℝ))) u :=
      (hcd.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    have hne : fderiv ℝ F u ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
      rw [← hL1] at hd0
      exact hd0
    filter_upwards [hcont.eventually_ne hne] with p hp
    exact isInvertible_of_apply_one_ne_zero hp
  set ψ := hcd.implicitFunction hpn hinv with hψ
  have hψc : ContDiffAt ℝ ∞ ψ 0 := hcd.contDiffAt_implicitFunction hpn hinv
  have hψ0 : ψ 0 = h 0 := hcd.implicitFunction_apply_self hpn hinv
  have hψeq : ∀ᶠ x in 𝓝 (0 : ℝ), F (x, ψ x) = F u := hcd.eventually_apply_implicitFunction hpn hinv
  have hψs : SmoothNear0 ψ := by
    refine smoothNear_of_implicit (c := F u) ?_ ?_ hψeq
    · rw [hψ0]
      exact hFev.and hinvev
    · exact ((hψc.of_le (by exact_mod_cast le_top : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞)).eventually
        (by simp)).mono fun y hy => hy.continuousAt
  set a : R_155 := gmk ψ hψs with ha
  refine ⟨a, ?_, ?_⟩
  · -- `f(a) = 0`
    change f.eval a = 0
    refine Subtype.ext ?_
    change gvHom (f.eval a) = gvHom 0
    rw [eval_eq_sum_range' (Nat.lt_succ_self _), map_sum, map_zero]
    have : (∑ i ∈ Finset.range N, gvHom (f.coeff i * a ^ i))
        = Germ.coeRingHom (𝓝 (0 : ℝ)) (fun x => F (x, ψ x)) := by
      have hfun : (fun x => F (x, ψ x)) = ∑ i ∈ Finset.range N, g i * ψ ^ i := by
        funext x; simp [hF]
      rw [hfun, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_mul, map_pow, gvHom_apply, coe_rep]
      rfl
    rw [this]
    change ((fun x => F (x, ψ x) : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ)
    exact Germ.coe_eq.mpr (hψeq.mono fun x hx => by simp only [Pi.zero_apply]; rw [hx, hFu])
  · rw [mem_maximalIdeal_iff, map_sub, ev0_eq (f := ψ) rfl, hev0a, hψ0, sub_self]

end DartLean
