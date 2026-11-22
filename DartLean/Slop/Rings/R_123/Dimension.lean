module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_123.Elements
public import DartLean.Slop.Dimension.WeakGlobalDimColonLoop
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import DartLean.Slop.Rings.R_123.P_118

@[expose] public section

open PowerSeries

namespace DartLean

/-- DART records Krull dimension `1` for this ring: `≤ 1` because every nonzero prime is the
maximal ideal, and `≥ 1` because a domain of dimension `0` is a field. -/
@[dart_ring_fact]
theorem R_123_krullDim_eq : ringClassicalKrullDim R_123 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine eq_of_le_of_not_lt ?_ fun h' ↦ R_123_not_isField ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim R_123 ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain

/-- **`#R_123 = 𝔠`** (DART `DIM_000003`): a subring of `ℂ[[X]]` (of cardinality `𝔠`) containing
`X · ℂ`. -/
@[dart_ring_fact]
theorem R_123_card_eq : Cardinal.mk R_123 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have h : Cardinal.mk (PowerSeries ℂ) = Cardinal.continuum :=
      mk_arrow_eq_continuum (by rw [Cardinal.mk_complex])
    rw [← h]
    exact Cardinal.mk_le_of_injective Subtype.val_injective
  · rw [← Cardinal.mk_complex]
    refine Cardinal.mk_le_of_injective
      (f := fun c : ℂ => (⟨PowerSeries.X * PowerSeries.C c, ?_⟩ : R_123)) ?_
    · rw [mem_R_123]
      simpa using isAlgebraic_zero
    · intro a b h
      have := congrArg (fun f : R_123 => PowerSeries.coeff 1 (f : PowerSeries ℂ)) h
      simpa using this

/-! ### Weak global dimension and global dimension: `∞`

`R = ℚ̄ + X ℂ⟦X⟧` with `𝔪 = X ℂ⟦X⟧`.  The colon loop (`ColonLoop.weakGlobalDim_eq_top_of_colon_retract`)
with `K = 𝔪`, `L = X R ⊆ 𝔪`:
* `L ≅ R` is flat;
* `𝔪 ⧸ X R ≅ ℂ ⧸ ℚ̄` (read off the `X`-coefficient), a `ℚ̄ = R ⧸ 𝔪`-vector space, and
  `R ⧸ 𝔪` is a retract of it: `[r] ↦ [r · cX]` and `[k] ↦ ψ(coeff₁ k)` for a `ℚ̄`-linear
  `ψ : ℂ → ℚ̄` killing `ℚ̄` with `ψ c = 1` (`c` transcendental);
* `𝔪` is not flat: `X ∤ cX`, `cX ∤ X`, and `X ∉ 𝔪²` (`X`-coefficient), contradicting
  `ColonLoop.dvd_or_dvd_or_mem_of_flat_ideal`. -/

namespace R_123

theorem mem_F_iff {z : ℂ} : z ∈ DartLean.L_123 ↔ z ∈ QBar := Iff.rfl

/-- A constant power series with algebraic constant. -/
noncomputable def cst (q : DartLean.L_123) : R_123 :=
  ⟨PowerSeries.C (q : ℂ), by rw [mem_R_123, PowerSeries.constantCoeff_C]; exact mem_QBar.mp q.property⟩

theorem coeff_one_mul (f g : PowerSeries ℂ) :
    coeff 1 (f * g) = constantCoeff f * coeff 1 g + coeff 1 f * constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp

theorem exists_psi : ∃ ψ : ℂ →ₗ[DartLean.L_123] DartLean.L_123, ψ 1 = 0 ∧ ψ cTrans = 1 := by
  have hx : cTrans ∉ (DartLean.L_123 ∙ (1 : ℂ)) := by
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    apply cTrans_notMem_QBar
    rw [← hq, Algebra.smul_def, mul_one]
    exact q.property
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(f cTrans)⁻¹ • f, ?_, ?_⟩
  · have : f 1 ∈ (DartLean.L_123 ∙ (1 : ℂ)).map f := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
    rw [hmap, Submodule.mem_bot] at this
    simp [this]
  · simp [inv_mul_cancel₀ hf]

theorem psi_mem (ψ : ℂ →ₗ[DartLean.L_123] DartLean.L_123) (q : DartLean.L_123) (z : ℂ) :
    ψ ((q : ℂ) * z) = q * ψ z := by
  rw [show (q : ℂ) * z = q • z from (Algebra.smul_def q z).symm, map_smul, smul_eq_mul]

theorem const_mem_F (r : R_123) : constantCoeff (r : PowerSeries ℂ) ∈ DartLean.L_123 :=
  mem_QBar.mpr (mem_R_123.mp r.property)

theorem sub_cst_mem (r : R_123) :
    r - cst ⟨_, const_mem_F r⟩ ∈ IsLocalRing.maximalIdeal R_123 := by
  rw [DartLean.R_123_mem_maximalIdeal]
  simp [cst]

theorem not_flat_maximalIdeal : ¬ Module.Flat R_123 (IsLocalRing.maximalIdeal R_123) := by
  intro hK
  have hx : x_123 ∈ IsLocalRing.maximalIdeal R_123 := by rw [DartLean.R_123_mem_maximalIdeal]; simp [x_123]
  have hcx : cx_123 ∈ IsLocalRing.maximalIdeal R_123 := by rw [DartLean.R_123_mem_maximalIdeal]; simp [cx_123]
  rcases ColonLoop.dvd_or_dvd_or_mem_of_flat_ideal _ hK hx hcx with h | h | h
  · exact not_x_dvd_cx h
  · exact not_cx_dvd_x h
  · have key : ∀ y ∈ IsLocalRing.maximalIdeal R_123 * IsLocalRing.maximalIdeal R_123,
        coeff 1 (y : PowerSeries ℂ) = 0 := by
      intro y hy
      refine Submodule.mul_induction_on hy (fun m hm n hn => ?_) (fun y z hy hz => ?_)
      · rw [DartLean.R_123_mem_maximalIdeal] at hm hn
        change coeff 1 ((m : PowerSeries ℂ) * (n : PowerSeries ℂ)) = 0
        rw [coeff_one_mul, hm, hn]; ring
      · change coeff 1 ((y : PowerSeries ℂ) + (z : PowerSeries ℂ)) = 0; rw [map_add, hy, hz, add_zero]
    have := key _ h
    simp [x_123] at this

end R_123

open R_123 in
/-- **`w.gl.dim R_123 = ∞`** (DART `DIM_000005`), via the colon loop at `𝔪 ⊇ X R`. -/
@[dart_ring_fact]
theorem R_123_weakGlobalDim_eq : weakGlobalDim R_123 = ⊤ := by
  classical
  obtain ⟨ψ, hψ1, hψc⟩ := exists_psi
  set K := IsLocalRing.maximalIdeal R_123
  have hx : x_123 ∈ K := by rw [DartLean.R_123_mem_maximalIdeal]; simp [x_123]
  have hcx : cx_123 ∈ K := by rw [DartLean.R_123_mem_maximalIdeal]; simp [cx_123]
  set L : Submodule R_123 K := R_123 ∙ (⟨x_123, hx⟩ : K)
  have hinj : Function.Injective (LinearMap.toSpanSingleton R_123 K ⟨x_123, hx⟩) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    have : r * x_123 = 0 := by simpa using congrArg Subtype.val hr
    exact (mul_eq_zero.mp this).resolve_right x_123_ne_zero
  have hL : Module.Flat R_123 L := by
    have e := LinearEquiv.ofInjective _ hinj
    rw [← LinearMap.span_singleton_eq_range] at e
    exact Module.Flat.of_linearEquiv e.symm
  -- `φ₀ : 𝔪 → R ⧸ 𝔪`, `k ↦ [ψ (coeff₁ k)]`.
  let φ₀ : K →ₗ[R_123] R_123 ⧸ K :=
    { toFun := fun k => Ideal.Quotient.mk K (cst (ψ (coeff 1 ((k : R_123) : PowerSeries ℂ))))
      map_add' := fun k l => by
        rw [← map_add]
        congr 1
        apply Subtype.ext
        simp [cst]
      map_smul' := fun r k => by
        rw [RingHom.id_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq]
        have hk0 : constantCoeff (((k : R_123) : PowerSeries ℂ)) = 0 := DartLean.R_123_mem_maximalIdeal.mp k.property
        rw [DartLean.R_123_mem_maximalIdeal]
        change constantCoeff (PowerSeries.C ((ψ (coeff 1 (((r • k : K) : R_123) : PowerSeries ℂ)) : DartLean.L_123) : ℂ)
          - (r : PowerSeries ℂ) * PowerSeries.C ((ψ (coeff 1 ((k : R_123) : PowerSeries ℂ)) : DartLean.L_123) : ℂ)) = 0
        have hrk : (((r • k : K) : R_123) : PowerSeries ℂ) = (r : PowerSeries ℂ) * ((k : R_123) : PowerSeries ℂ) := rfl
        rw [hrk, coeff_one_mul, hk0, mul_zero, add_zero,
          show constantCoeff (r : PowerSeries ℂ) = ((⟨_, const_mem_F r⟩ : DartLean.L_123) : ℂ) from rfl,
          psi_mem ψ]
        simp }
  have hLker : L ≤ LinearMap.ker φ₀ := by
    intro k hk
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hk
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk K (cst (ψ (coeff 1 ((s : PowerSeries ℂ) * X)))) = 0
    rw [show coeff 1 ((s : PowerSeries ℂ) * X) = ((⟨_, const_mem_F s⟩ : DartLean.L_123) : ℂ) * 1 by
      rw [coeff_one_mul]; simp]
    rw [psi_mem ψ, hψ1, mul_zero, Ideal.Quotient.eq_zero_iff_mem, DartLean.R_123_mem_maximalIdeal]
    simp [cst]
  let φ : (K ⧸ L) →ₗ[R_123] (R_123 ⧸ K) := L.liftQ φ₀ hLker
  let g : R_123 →ₗ[R_123] K ⧸ L := L.mkQ ∘ₗ LinearMap.toSpanSingleton R_123 K ⟨cx_123, hcx⟩
  have hg : K ≤ LinearMap.ker g := by
    intro r hr
    obtain ⟨h, hh⟩ := PowerSeries.X_dvd_iff.mpr (DartLean.R_123_mem_maximalIdeal.mp hr)
    have hs : PowerSeries.C cTrans * X * h ∈ R_123 :=
      mem_R_123_of_constantCoeff_eq_zero (by simp)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    refine ⟨⟨_, hs⟩, Subtype.ext (Subtype.ext ?_)⟩
    change PowerSeries.C cTrans * X * h * X = (r : PowerSeries ℂ) * (PowerSeries.C cTrans * X)
    rw [hh]; ring
  let ι : (R_123 ⧸ K) →ₗ[R_123] (K ⧸ L) := K.liftQ g hg
  refine ColonLoop.weakGlobalDim_eq_top_of_colon_retract K not_flat_maximalIdeal L hL ι φ ?_
  intro x
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K x
  change Ideal.Quotient.mk K (cst (ψ (coeff 1 ((r : PowerSeries ℂ) * (PowerSeries.C cTrans * X))))) =
    Ideal.Quotient.mk K r
  rw [show coeff 1 ((r : PowerSeries ℂ) * (PowerSeries.C cTrans * X)) =
      ((⟨_, const_mem_F r⟩ : DartLean.L_123) : ℂ) * cTrans by
    rw [coeff_one_mul]; simp]
  rw [psi_mem ψ, hψc, mul_one, Ideal.Quotient.eq]
  have := sub_cst_mem r
  rw [← neg_mem_iff, neg_sub] at this
  exact this

/-- **`gl.dim R_123 = ∞`** (DART `DIM_000004`, left). -/
@[dart_ring_fact]
theorem R_123_globalDimension_eq : globalDimension.{0} R_123 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_123_weakGlobalDim_eq

end DartLean
