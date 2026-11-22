module

public import DartLean.Slop.Rings.R_212.Dimension
public import DartLean.Slop.Rings.R_213.Def
public import DartLean.Slop.Dimension.FlatDimensionChangeOfRings
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import MathlibPRs.PR29703.RingTheory.RegularLocalRing.Syzygy

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000213` has cardinality `#K ^ ℵ₀`** (`DIM_000003`): `#R⟦t⟧ = #R ^ ℵ₀` and
`#R_212 = max ℵ₀ #K` (`R_212_card_eq`), while `(max ℵ₀ κ) ^ ℵ₀ = κ ^ ℵ₀` for `κ ≥ 2`. -/
@[dart_ring_fact]
theorem R_213_card_eq (prm : R_213.Param.{u}) : Cardinal.mk (R_213 prm) = (#prm.K) ^ ℵ₀ := by
  change #(PowerSeries (R_212 prm)) = _
  rw [CardFam.mk_powerSeries, R_212_card_eq]
  exact CardFam.max_aleph0_power_aleph0 (two_le_iff.mpr ⟨0, 1, zero_ne_one⟩)

/-- **`ringKrullDim R_213 = ⊤`** (`DIM_000001`): `R_212⟦t⟧` maps onto `R_212` (constant
coefficient), which has infinite Krull dimension (`R_212_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_213_krullDim_eq (prm : R_213.Param.{u}) : ringClassicalKrullDim (R_213 prm) = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine top_le_iff.mp ?_
  rw [← ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_212_krullDim_eq prm))]
  change ringKrullDim (R_212 prm) ≤ ringKrullDim (PowerSeries (R_212 prm))
  exact ringKrullDim_le_of_surjective (PowerSeries.constantCoeff (R := R_212 prm))
    fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩

namespace R_213

open R_212 R_212

variable (prm : R_212.Param.{u})

/-- The localization `L_n = K'[Y₀, …, Y_{n-1}]_{(Y)}` of `R_212` (`R_212_weakGlobalDim_eq`) has weak
global dimension exactly `n`: `≥ n` as a regular local ring of dimension `≥ n`, `≤ n` as a
localization of `K'[Y₀, …, Y_{n-1}]` (Hilbert's syzygy theorem). -/
theorem weakGlobalDim_L (n : ℕ) : weakGlobalDim (L prm n) = (n : WithBot ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hA : weakGlobalDim (A prm n) ≤ (n : WithBot ℕ∞) := by
      refine (weakGlobalDim_le_globalDimension _).trans ?_
      rw [Hilberts_Syzygy.{u, u} (K' prm)]
      simp
    exact weakGlobalDim_localization_le _ hA
  · rw [← globalDimension_eq_weakGlobalDim]
    exact le_globalDimension (K' prm) n

/-- For every `n`, `R_212` has a localization of weak global dimension exactly `n`. -/
theorem exists_localization (n : ℕ) :
    ∃ V : Submonoid (R_212 prm), weakGlobalDim (Localization V) = (n : WithBot ℕ∞) := by
  let _ : Algebra (R_212Base prm) (L prm n) := (G prm n).toAlgebra
  have := isLocalization_U prm n
  let _ : Algebra (R_212 prm) (L prm n) := IsLocalization.localizationAlgebraOfSubmonoidLe
    (R_212 prm) (L prm n) (S_212 prm) (U prm n) (S_212_le_U prm n)
  have := IsLocalization.localization_isScalarTower_of_submonoid_le
    (R_212 prm) (L prm n) (S_212 prm) (U prm n) (S_212_le_U prm n)
  let V := (U prm n).map (algebraMap (R_212Base prm) (R_212 prm))
  have : IsLocalization V (L prm n) := IsLocalization.isLocalization_of_submonoid_le
    (R_212 prm) (L prm n) (S_212 prm) (U prm n) (S_212_le_U prm n)
  let ψ : Localization V ≃+* L prm n :=
    (IsLocalization.algEquiv V (Localization V) (L prm n)).toRingEquiv
  exact ⟨V, (WeakGlobalDimSymm.weakGlobalDim_eq_of_ringEquiv ψ).trans (weakGlobalDim_L prm n)⟩

theorem X_mem_nonZeroDivisors : (PowerSeries.X : PowerSeries (R_212 prm)) ∈
    nonZeroDivisors (PowerSeries (R_212 prm)) := by
  refine mem_nonZeroDivisors_iff_right.mpr fun z hz ↦ ?_
  ext n
  have := congrArg (PowerSeries.coeff (n + 1)) hz
  rwa [PowerSeries.coeff_succ_mul_X, map_zero] at this

theorem span_X_eq_ker :
    Ideal.span {(PowerSeries.X : PowerSeries (R_212 prm))} =
      RingHom.ker (PowerSeries.constantCoeff (R := R_212 prm)) := by
  ext f
  rw [Ideal.mem_span_singleton, RingHom.mem_ker, PowerSeries.X_dvd_iff]

/-- `R_212⟦X⟧ ⧸ (X) ≃+* R_212`. -/
noncomputable def quotXEquiv :
    FlatChangeOfRings.Bq (PowerSeries.X : PowerSeries (R_212 prm)) ≃+* R_212 prm :=
  (Ideal.quotEquivOfEq (span_X_eq_ker prm)).trans
    (RingHom.quotientKerEquivOfSurjective fun a ↦ ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩)

end R_213

/-- **`w.gl.dim R_213 = ∞`** (`DIM_000005`).  `R_212` has localizations `L_n` of weak global
dimension exactly `n` for every `n` (`R_213.exists_localization`), so it has modules of every
finite flat dimension; since `X` is a nonzerodivisor of `R_212⟦X⟧` with quotient `R_212`, the first
change of rings theorem (`FlatChangeOfRings.weakGlobalDim_eq_top_of_quotient`) lifts each to a
module of flat dimension one more over `R_212⟦X⟧`.  (No flatness of `R_212⟦X⟧` over the non-coherent
`R_212` is needed.) -/
@[dart_ring_fact]
theorem R_213_weakGlobalDim_eq (prm : R_213.Param.{u}) : weakGlobalDim (R_213 prm) = ⊤ := by
  change weakGlobalDim (PowerSeries (R_212 prm)) = ⊤
  refine FlatChangeOfRings.weakGlobalDim_eq_top_of_quotient (R_213.X_mem_nonZeroDivisors prm)
    (R_213.quotXEquiv prm) fun k ↦ ?_
  obtain ⟨V, hV⟩ := R_213.exists_localization prm (k + 1)
  exact FlatChangeOfRings.exists_module_of_localization V k hV

/-- **`gl.dim R_213 = ∞`** (`DIM_000004`): `w.gl.dim ≤ gl.dim`. -/
@[dart_ring_fact]
theorem R_213_globalDimension_eq (prm : R_213.Param.{u}) : globalDimension.{u} (R_213 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_213_weakGlobalDim_eq prm)

/-- **`r.gl.dim R_213 = ∞`** (`R_213` is commutative). -/
@[dart_ring_fact]
theorem R_213_globalDimension_op_eq (prm : R_213.Param.{u}) :
    globalDimension.{u} (R_213 prm)ᵐᵒᵖ = ⊤ := by
  rw [← globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite (R_213 prm)),
    R_213_globalDimension_eq]

end DartLean
