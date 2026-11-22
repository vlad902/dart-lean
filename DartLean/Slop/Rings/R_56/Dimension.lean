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

/-- **DART's `DIM_000001` for `RING_000056`: `0`.**  `R = T(S, D)` has the classical Krull
dimension of `S = D ⊗_F F(x)` (`ringClassicalKrullDim_trivSqZeroExt`), and `S` is simple
(`R_56.isSimpleRing_S`), so its only prime is `0`. -/
@[dart_ring_fact]
theorem R_56_krullDim_eq (prm : R_56.Param.{u}) :
    ringClassicalKrullDim (R_56 prm) = 0 := by
  change ringClassicalKrullDim (TrivSqZeroExt (R_56.S prm) prm.D) = 0
  rw [ringClassicalKrullDim_trivSqZeroExt]
  exact ringClassicalKrullDim_eq_zero_of_isSimpleRing _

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
