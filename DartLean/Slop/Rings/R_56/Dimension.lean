module

public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_56.LeftGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.CountableWeakGlobalDimTwo
public import DartLean.Slop.Rings.R_56.Properties

@[expose] public section

namespace DartLean

universe u

/-- DART's `DIM_000002` (composition length) for `RING_000056`, **left** value: `∞`
(`R_56` is not left Artinian, `not_P_63_left_R_56`). -/
@[dart_ring_fact]
theorem R_56_length_eq (prm : R_56.Param.{u}) : Module.length (R_56 prm) (R_56 prm) = ⊤ :=
  (length_self_eq_top_iff_not_P_63_left _).2 (not_P_63_left_R_56 prm)

/-- DART's `DIM_000002` (composition length) for `RING_000056`, **right** value: `∞`
(`R_56` is not right Artinian, `not_P_63_right_R_56`). -/
@[dart_ring_fact]
theorem R_56_length_op_eq (prm : R_56.Param.{u}) :
    Module.length (R_56 prm)ᵐᵒᵖ (R_56 prm)ᵐᵒᵖ = ⊤ :=
  (length_op_eq_top_iff_not_P_63_right _).2 (not_P_63_right_R_56 prm)

/-- **`#R_56 = ℵ₀`** (DART `DIM_000003`): for every parameter, `R_56` is countable, and infinite since `D` contains the transcendental `a`. -/
@[dart_ring_fact]
theorem R_56_card_eq (prm : R_56.Param.{u}) : Cardinal.mk (R_56 prm) = Cardinal.aleph0 := by
  have : Countable (R_56 prm) := P_149_R_56 prm
  have : Infinite prm.D := Infinite.of_injective
    (Polynomial.aeval prm.a : Polynomial prm.F →ₐ[prm.F] prm.D)
    (transcendental_iff_injective.mp prm.transcendental)
  have : Infinite (R_56 prm) :=
    Infinite.of_injective (TrivSqZeroExt.inr : prm.D → TrivSqZeroExt (R_56.S prm) prm.D)
      TrivSqZeroExt.inr_injective
  exact Cardinal.mk_eq_aleph0 _

/-- **DART's `DIM_000001` for `RING_000056`: `0`.**  `R = T(S, D)` has the classical Krull
dimension of `S = D ⊗_F F(x)` (`ringClassicalKrullDim_trivSqZeroExt`), and `S` is simple
(`R_56.isSimpleRing_S`), so its only prime is `0`. -/
@[dart_ring_fact]
theorem R_56_krullDim_eq (prm : R_56.Param.{u}) :
    ringClassicalKrullDim (R_56 prm) = 0 := by
  change ringClassicalKrullDim (TrivSqZeroExt (R_56.S prm) prm.D) = 0
  rw [ringClassicalKrullDim_trivSqZeroExt]
  exact ringClassicalKrullDim_eq_zero_of_isSimpleRing _

/-- **DART's `DIM_000004` (global dimension) for `RING_000056`, right value: `2`.**  Every right
ideal of `T(S, D)` is principal, `(c, m) R ≅ R` for `c ≠ 0` and `(0, w) R` has a free syzygy, while
`(0, 1) R` is not projective. -/
@[dart_ring_fact]
theorem R_56_globalDimension_op_eq (prm : R_56.Param.{u}) :
    globalDimension.{u} (R_56 prm)ᵐᵒᵖ = 2 := by
  have : IsPrincipalIdealRing (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ := P_66_right_R_56 prm
  exact globalDimension_op_trivSqZeroExt_eq_two (R_56.smul_eq_zero_imp prm)
    (R_56.exists_op_smul_eq_zero prm) one_ne_zero

/-- **DART's `DIM_000004` (global dimension) for `RING_000056`, left value: `3`.**  `R` is countable
with `w.gl.dim R = 2`, so `l.gl.dim R ≤ 3` (Jensen); `pd (R ⧸ R (t, 0)) = 3` because the left ideal
`{r | r (t, 0) = 0} ⊆ 0 ⊕ D` is not projective. -/
@[dart_ring_fact]
theorem R_56_globalDimension_eq (prm : R_56.Param.{u}) : globalDimension.{u} (R_56 prm) = 3 := by
  have hcount : Countable (R_56 prm) := P_149_R_56 prm
  have hle : globalDimension.{u} (R_56 prm) ≤ 3 :=
    CountableWeakGlobalDimTwo.globalDimension_le_three_of_countable_of_weakGlobalDim_le_two
      (R_56.weakGlobalDim_eq_two prm).le
  have hnot : ¬ globalDimension.{u} (R_56 prm) ≤ ((2 : ℕ) : WithBot ℕ∞) := fun h ↦
    R_56.not_hasPDLT_quot_spanτ prm ((globalDimension_le_iff (R_56 prm) 2).mp h _)
  induction h : globalDimension.{u} (R_56 prm) with
  | bot => rw [h] at hnot; exact absurd bot_le hnot
  | coe y =>
    rw [h] at hle hnot
    induction y with
    | top => exact absurd hle (by decide)
    | coe k =>
      have h1' : (k : ℕ∞) ≤ 3 := WithBot.coe_le_coe.mp hle
      have h1 : k ≤ 3 := by exact_mod_cast h1'
      have h2 : ¬ k ≤ 2 := fun hk ↦ hnot (WithBot.coe_le_coe.mpr (by exact_mod_cast hk))
      have : k = 3 := by omega
      subst this; rfl

/-- **DART's `DIM_000005` (weak global dimension) for `RING_000056`: `2`.**  `≤ 2` from the right
ideals; the left ideal `R (t, 0)` is not flat since `(0, 1)(t, 0) = 0` is a nontrivial relation
(`R_56.weakGlobalDim_eq_two`). -/
@[dart_ring_fact]
theorem R_56_weakGlobalDim_eq (prm : R_56.Param.{u}) : weakGlobalDim (R_56 prm) = 2 :=
  R_56.weakGlobalDim_eq_two prm

end DartLean
