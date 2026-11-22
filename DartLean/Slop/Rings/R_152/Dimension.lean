module

public import DartLean.Slop.Rings.R_152.Uniform
public import DartLean.Slop.Rings.R_152.Def
public import DartLean.Slop.Rings.R_152.Properties
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.OrthogonalIdempotentUniform
public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.QuasiFrobenius.MininjectiveKaschSocle

@[expose] public section

open Matrix

namespace DartLean

/-- `DIM_000001` for `RING_000152`: classical Krull dimension `0`. -/
@[dart_ring_fact]
theorem R_152_krullDim_eq : ringClassicalKrullDim R_152 = 0 :=
  T_544 (Or.inl P_63_left_R_152)

/-- DART's `DIM_000006` (uniform dimension) for `RING_000152`, `Cℓ_{2,1}(ℝ) ≅ M₂(ℝ) × M₂(ℝ)`:
**`4`, on the left**.  The four column ideals `M₂(ℝ)Eⱼ` of the two factors are minimal, hence
uniform, and their direct sum is all of `R_152`.

(DART derives this value from `LOG_000545` — semisimple plus composition length `4` — but the
composition length is itself unformalized, so the decomposition is produced directly here.) -/
@[dart_ring_fact]
theorem R_152_udim_eq : udim R_152 R_152 = 4 := by
  obtain ⟨ho1, ho2⟩ := R_152_uR_orthogonal
  have h1 : IsUniformSum 1 (Ideal.span ({R_152_uR 1} : Set R_152)) :=
    ⟨Ideal.span {R_152_uR 1}, ⊥, DartLean.MinInjKasch.isUniformSubmodule_of_isAtom (R_152_isAtom_uR 1), rfl,
      disjoint_bot_right, (sup_bot_eq _).symm⟩
  have h2 : IsUniformSum 2 (Ideal.span ({R_152_s2} : Set R_152)) := by
    rw [← R_152_uR_sum]
    exact isUniformSum_span_add (R_152_uR_idem 0) (R_152_uR_idem 1) ho1 ho2
      (DartLean.MinInjKasch.isUniformSubmodule_of_isAtom (R_152_isAtom_uR 0)) h1
  have h3 : IsUniformSum 3 (Ideal.span ({R_152_s3} : Set R_152)) := by
    rw [← R_152_uL_one_sum]
    refine isUniformSum_span_add (R_152_uL_idem 1) R_152_sndOne_idem ?_ ?_
      (DartLean.MinInjKasch.isUniformSubmodule_of_isAtom (R_152_isAtom_uL 1)) h2
    · refine Prod.ext ?_ ?_ <;> simp [R_152_uL, R_152_s2]
    · refine Prod.ext ?_ ?_ <;> simp [R_152_uL, R_152_s2]
  have h4 : IsUniformSum 4 (Ideal.span ({(1 : R_152)} : Set R_152)) := by
    rw [← R_152_uL_zero_sum]
    refine isUniformSum_span_add (R_152_uL_idem 0) R_152_mid_idem ?_ ?_
      (DartLean.MinInjKasch.isUniformSubmodule_of_isAtom (R_152_isAtom_uL 0)) h3
    · refine Prod.ext ?_ ?_ <;>
        simp [R_152_uL, R_152_s3, R_152_E_orthogonal (show (0 : Fin 2) ≠ 1 by decide)]
    · refine Prod.ext ?_ ?_ <;>
        simp [R_152_uL, R_152_s3, R_152_E_orthogonal (show (1 : Fin 2) ≠ 0 by decide)]
  rw [Ideal.span_singleton_one] at h4
  exact udim_eq_of_isUniformSum h4 isEssential_top

/-- DART's `DIM_000006` for `RING_000152` **on the right**: also `4`. -/
@[dart_ring_fact]
theorem R_152_udim_op_eq : udim R_152ᵐᵒᵖ R_152ᵐᵒᵖ = 4 := by
  obtain ⟨ho1, ho2⟩ := R_152_uR_orthogonal
  have hop : ∀ a b : R_152, MulOpposite.op a * MulOpposite.op b = MulOpposite.op (b * a) :=
    fun a b => rfl
  have h1 : IsUniformSum 1 (Ideal.span ({MulOpposite.op (R_152_uR 1)} : Set R_152ᵐᵒᵖ)) :=
    ⟨_, ⊥, DartLean.MinInjKasch.isUniformSubmodule_of_isAtom (R_152_op_isAtom_uR 1), rfl,
      disjoint_bot_right, (sup_bot_eq _).symm⟩
  have h2 : IsUniformSum 2 (Ideal.span ({MulOpposite.op R_152_s2} : Set R_152ᵐᵒᵖ)) := by
    rw [← R_152_uR_sum, MulOpposite.op_add]
    exact isUniformSum_span_add (R_152_op_idem (R_152_uR_idem 0))
      (R_152_op_idem (R_152_uR_idem 1)) (by rw [hop, ho2, MulOpposite.op_zero])
      (by rw [hop, ho1, MulOpposite.op_zero])
      (DartLean.MinInjKasch.isUniformSubmodule_of_isAtom (R_152_op_isAtom_uR 0)) h1
  have h3 : IsUniformSum 3 (Ideal.span ({MulOpposite.op R_152_s3} : Set R_152ᵐᵒᵖ)) := by
    rw [← R_152_uL_one_sum, MulOpposite.op_add]
    refine isUniformSum_span_add (R_152_op_idem (R_152_uL_idem 1))
      (R_152_op_idem R_152_sndOne_idem) ?_ ?_
      (DartLean.MinInjKasch.isUniformSubmodule_of_isAtom (R_152_op_isAtom_uL 1)) h2
    · rw [hop, show R_152_s2 * R_152_uL 1 = 0 from ?_, MulOpposite.op_zero]
      refine Prod.ext ?_ ?_ <;> simp [R_152_uL, R_152_s2]
    · rw [hop, show R_152_uL 1 * R_152_s2 = 0 from ?_, MulOpposite.op_zero]
      refine Prod.ext ?_ ?_ <;> simp [R_152_uL, R_152_s2]
  have h4 : IsUniformSum 4 (Ideal.span ({(1 : R_152ᵐᵒᵖ)} : Set R_152ᵐᵒᵖ)) := by
    rw [show (1 : R_152ᵐᵒᵖ) = MulOpposite.op (1 : R_152) from rfl, ← R_152_uL_zero_sum,
      MulOpposite.op_add]
    refine isUniformSum_span_add (R_152_op_idem (R_152_uL_idem 0))
      (R_152_op_idem R_152_mid_idem) ?_ ?_
      (DartLean.MinInjKasch.isUniformSubmodule_of_isAtom (R_152_op_isAtom_uL 0)) h3
    · rw [hop, show R_152_s3 * R_152_uL 0 = 0 from ?_, MulOpposite.op_zero]
      refine Prod.ext ?_ ?_ <;>
        simp [R_152_uL, R_152_s3, R_152_E_orthogonal (show (1 : Fin 2) ≠ 0 by decide)]
    · rw [hop, show R_152_uL 0 * R_152_s3 = 0 from ?_, MulOpposite.op_zero]
      refine Prod.ext ?_ ?_ <;>
        simp [R_152_uL, R_152_s3, R_152_E_orthogonal (show (0 : Fin 2) ≠ 1 by decide)]
  rw [Ideal.span_singleton_one] at h4
  exact udim_eq_of_isUniformSum h4 isEssential_top

/-- **`#R_152 = 𝔠`** (DART `DIM_000003`): `M₂(ℝ) × M₂(ℝ)`. -/
@[dart_ring_fact]
theorem R_152_card_eq : Cardinal.mk R_152 = Cardinal.continuum := by
  change Cardinal.mk (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [Cardinal.mk_prod, mk_matrix_fin_eq 2 (by norm_num), Cardinal.mk_real]
  simp

end DartLean
