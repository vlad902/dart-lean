module

public import DartLean.Slop.Modules.Coherent
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_155.SmoothDivision
public import DartLean.Slop.Rings.R_155.ZeroDivisorPair
public import Mathlib.RingTheory.Nakayama

@[expose] public section

namespace DartLean

open Filter Topology
open scoped ContDiff

/-! # `RING_000155` = `C^∞_0(ℝ)` is not coherent (`PROP_000087`)

DART cites <https://math.stanford.edu/~vakil/216blog/incoherent.pdf> for this cell.  The argument
formalized here is the Nakayama one.

Coherence forces the annihilator of every element to be finitely generated
(`fg_leftAnnihilator_singleton_of_coherent`, `DartLean/Slop/Modules/Coherent.lean`).  Take

  `h = ` the germ of `expNegInvGlue` (`= e^{−1/x}` for `x > 0`, `0` for `x ≤ 0`),
  `J = ann(h)`.

* `J ≠ ⊥`: the mirror germ `g(x) = h(−x)` lies in `J` and is nonzero (this is exactly the
  zero-divisor pair of `P_8`).
* `J ≤ 𝔪 · J`: an element of `J` is represented by a function vanishing on a whole right
  half-neighbourhood of `0`, in particular vanishing **at** `0`; Hadamard division
  (`R_155.exists_contDiff_mul_eq`) writes it as `x · v`, and `v ∈ J` because `x` is a
  nonzerodivisor (`germX_mul_eq_zero`).  Since `x = germX` is a non-unit it lies in the maximal
  ideal of this local ring.
* `germSmooth` is **local**: a germ is a unit as soon as its value at `0` is nonzero
  (`isUnit_gmk_of_ne_zero`), so of `a` and `1 − a` one is always a unit.

Nakayama (`Submodule.eq_bot_of_le_smul_of_le_jacobson`) then says a finitely generated `J`
with `J ≤ 𝔪 J` is `⊥` — contradiction.  Hence `J` is not finitely generated and the ring is not
coherent. -/

namespace R_155.Coherent

open R_155.Domain

/-- The germ of `expNegInvGlue`, the element whose annihilator is not finitely generated. -/
noncomputable def hGerm : ↥germSmooth := gmk fR fR_smoothNear0

/-- The annihilator ideal `J = ann(h)`. -/
noncomputable def J : Ideal ↥germSmooth := leftAnnihilator ({hGerm} : Set ↥germSmooth)

theorem gmk_mul' {f g : ℝ → ℝ} (hf : SmoothNear0 f) (hg : SmoothNear0 g) :
    gmk f hf * gmk g hg = gmk (f * g) (hf.mul hg) := rfl

/-! ### `germSmooth` is a local ring -/

theorem isUnit_or_isUnit_one_sub (a : ↥germSmooth) : IsUnit a ∨ IsUnit (1 - a) := by
  obtain ⟨f, hf, hxf⟩ := germSmooth_exists_rep a
  have ha : a = gmk f hf := Subtype.ext hxf
  rcases eq_or_ne (f 0) 0 with h0 | h0
  · right
    have h1 : (1 : ↥germSmooth) - a = gmk (fun t => 1 - f t) ((SmoothNear0.const 1).sub hf) := by
      refine Subtype.ext ?_
      change ((1 : ↥germSmooth) : Germ (𝓝 (0 : ℝ)) ℝ) - (a : Germ (𝓝 (0 : ℝ)) ℝ) = _
      rw [germSmooth_one_def, hxf, coe_gmk, ← Germ.coe_sub]
      rfl
    rw [h1]
    exact isUnit_gmk_of_ne_zero _ (by simp [h0])
  · left
    rw [ha]
    exact isUnit_gmk_of_ne_zero hf h0

noncomputable instance : IsLocalRing ↥germSmooth :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self isUnit_or_isUnit_one_sub

noncomputable instance : IsLocalRing R_155 := inferInstanceAs (IsLocalRing ↥germSmooth)

/-! ### `germX` is a non-unit -/

theorem germX_not_isUnit : ¬ IsUnit (germX) := by
  rintro ⟨w, hw⟩
  have h1 : germX * (↑w⁻¹ : ↥germSmooth) = 1 := by rw [← hw]; exact w.mul_inv
  obtain ⟨W, hW, hWrep⟩ := germSmooth_exists_rep (↑w⁻¹ : ↥germSmooth)
  have h2 : ((id : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) * ((W : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ)
      = ↑(1 : ℝ → ℝ) := by
    have := congrArg (Subtype.val) h1
    rw [germSmooth_one_def] at this
    simpa [germX, gmk, hWrep] using this
  rw [← Germ.coe_mul] at h2
  have h3 : ∀ᶠ x in 𝓝 (0 : ℝ), x * W x = 1 := (Germ.coe_eq.mp h2).mono fun x hx => hx
  have h4 : (0 : ℝ) * W 0 = 1 := h3.self_of_nhds
  simp at h4

theorem germX_mem_maximalIdeal : germX ∈ IsLocalRing.maximalIdeal ↥germSmooth :=
  (IsLocalRing.mem_maximalIdeal _).mpr germX_not_isUnit

/-! ### Elements of `J` vanish at `0` -/

theorem rep_eventually {u : ↥germSmooth} {f : ℝ → ℝ} (_hf : SmoothNear0 f)
    (hrep : (u : Germ (𝓝 (0 : ℝ)) ℝ) = ↑f) (hu : u ∈ J) :
    ∀ᶠ x in 𝓝 (0 : ℝ), f x * fR x = 0 := by
  have hu0 : u * hGerm = 0 :=
    mem_leftAnnihilator_singleton.mp (show u ∈ leftAnnihilator ({hGerm} : Set _) from hu)
  have hmul : (u : Germ (𝓝 (0 : ℝ)) ℝ) * ((fR : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = 0 := by
    simpa [hGerm, gmk] using congrArg (Subtype.val) hu0
  rw [hrep, ← Germ.coe_mul] at hmul
  have h2 : ((f * fR : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ) := by simpa using hmul
  exact (Germ.coe_eq.mp h2).mono fun x hx => hx

theorem rep_zero_of_mem {u : ↥germSmooth} {f : ℝ → ℝ} (hf : SmoothNear0 f)
    (hrep : (u : Germ (𝓝 (0 : ℝ)) ℝ) = ↑f) (hu : u ∈ J) : f 0 = 0 := by
  have hev := rep_eventually hf hrep hu
  by_contra hne
  have hcont : ∀ᶠ x in 𝓝 (0 : ℝ), |f x - f 0| < |f 0| := by
    have := Metric.tendsto_nhds.mp hf.continuousAt |f 0| (abs_pos.mpr hne)
    simpa [Real.dist_eq] using this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and hcont)
  obtain ⟨h1, h2⟩ := hball (show dist (ε / 2) (0 : ℝ) < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have hpos : 0 < fR (ε / 2) := expNegInvGlue.pos_of_pos (by linarith)
  have hz : f (ε / 2) = 0 := (mul_eq_zero.mp h1).resolve_right hpos.ne'
  rw [hz, zero_sub, abs_neg] at h2
  exact lt_irrefl _ h2

/-! ### `J ≤ 𝔪 J` -/

theorem J_le_smul : J ≤ IsLocalRing.maximalIdeal ↥germSmooth • J := by
  intro u hu
  obtain ⟨f, hf, hrep⟩ := germSmooth_exists_rep u
  have h0 : f 0 = 0 := rep_zero_of_mem hf hrep hu
  obtain ⟨v, hv', hev⟩ := R_155.exists_contDiff_mul_eq hf h0
  have hv : SmoothNear0 v := SmoothNear0.of_contDiff hv'
  have hfac : u = germX * gmk v hv := by
    refine Subtype.ext ?_
    rw [hrep]
    change ((f : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ)
      = ((germX : ↥germSmooth) : Germ (𝓝 (0 : ℝ)) ℝ) * ((gmk v hv : ↥germSmooth) : _)
    rw [germX, coe_gmk, coe_gmk, ← Germ.coe_mul]
    exact Germ.coe_eq.mpr (hev.mono fun x hx => hx)
  have hu0 : u * hGerm = 0 :=
    mem_leftAnnihilator_singleton.mp (show u ∈ leftAnnihilator ({hGerm} : Set _) from hu)
  have hvJ : gmk v hv ∈ J := by
    refine mem_leftAnnihilator_singleton.mpr (germX_mul_eq_zero (a := gmk v hv * hGerm) ?_)
    rw [← mul_assoc, ← hfac, hu0]
  rw [hfac, Ideal.smul_eq_mul]
  exact Ideal.mul_mem_mul germX_mem_maximalIdeal hvJ

/-! ### `J ≠ ⊥` -/

theorem gR_mem_J : gmk gR gR_smoothNear0 ∈ J := by
  simp only [J, mem_leftAnnihilator_singleton, hGerm]
  rw [mul_comm]
  exact gmk_mul_eq_zero

theorem J_ne_bot : J ≠ ⊥ := by
  intro hc
  refine gmk_gR_ne_zero ?_
  have := gR_mem_J
  rw [hc] at this
  simpa using this

/-! ### `J` is not finitely generated -/

theorem J_not_fg : ¬ J.FG := by
  intro hfg
  refine J_ne_bot ?_
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson
    (IsLocalRing.maximalIdeal ↥germSmooth) J hfg J_le_smul ?_
  exact (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge

end R_155.Coherent

/-- **`PROP_000087` ("coherent") fails for `RING_000155`.** -/
@[dart_ring_property]
theorem not_P_87_left_R_155 : ¬ P_87.left R_155 := by
  intro h
  exact R_155.Coherent.J_not_fg
    (fg_leftAnnihilator_singleton_of_coherent (R := ↥germSmooth) h R_155.Coherent.hGerm)

end DartLean
