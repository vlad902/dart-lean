module

public import DartLean.Slop.Rings.R_92.Def
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import DartLean.Slop.Rings.R_91.Dimension
public import DartLean.Slop.Rings.R_92.PowerSeries
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import TauCeti.RingTheory.KrullDimension.PowerSeries

@[expose] public section

open Cardinal MvPolynomial
open scoped nonZeroDivisors

namespace DartLean

/-- DART's `DIM_000003` (cardinality) for `RING_000092`, the `(x²+y²−1)`-adic completion of
`ℝ[x, y]`: **`𝔠`**.

*Upper bound*: the completion is a subtype of `∏ₙ ℝ[x,y]/Iⁿ`, and each factor is a quotient of
`ℝ[x,y]`, of cardinality `𝔠`; so `#R_92 ≤ 𝔠^ℵ₀ = 𝔠`.
*Lower bound*: the constants `ℝ ↪ R_92` are already distinct in the first stage
(the injection of `R_92_not_countable`).

Cardinality is a symmetric dimension, and `R_92` is commutative, so DART's two recorded values
are the same statement. -/
@[dart_ring_fact]
theorem R_92_card_eq : #R_92 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hsub : #R_92 ≤ #(∀ n : ℕ, MvPolynomial (Fin 2) ℝ ⧸
        (I_91 ^ n • ⊤ : Submodule (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ))) :=
      Cardinal.mk_subtype_le _
    refine hsub.trans ?_
    have hfac : ∀ n : ℕ, #(MvPolynomial (Fin 2) ℝ ⧸
        (I_91 ^ n • ⊤ : Submodule (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)))
        ≤ Cardinal.continuum := fun n => by
      refine (Cardinal.mk_le_of_surjective (Submodule.Quotient.mk_surjective _)).trans ?_
      exact le_of_eq cardinalMk_mvPolynomial_fin_two_real
    calc #(∀ n : ℕ, MvPolynomial (Fin 2) ℝ ⧸
            (I_91 ^ n • ⊤ : Submodule (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)))
        = Cardinal.prod (fun n : ℕ => #(MvPolynomial (Fin 2) ℝ ⧸
            (I_91 ^ n • ⊤ : Submodule (MvPolynomial (Fin 2) ℝ)
              (MvPolynomial (Fin 2) ℝ)))) := Cardinal.mk_pi _
      _ ≤ Cardinal.prod (fun _ : ℕ => Cardinal.continuum) := Cardinal.prod_le_prod _ _ hfac
      _ = Cardinal.continuum ^ Cardinal.aleph0 := by
            simp [Cardinal.prod_const]
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  · have hinj : Function.Injective
        (fun r : ℝ ↦ AdicCompletion.of I_91 (MvPolynomial (Fin 2) ℝ) (C r)) := by
      intro a b hab
      have h1 := congrArg (AdicCompletion.evalOneₐ I_91) hab
      rw [evalOneₐ_of_92, evalOneₐ_of_92] at h1
      exact π_91_C_injective h1
    have := Cardinal.mk_le_of_injective hinj
    rwa [Cardinal.mk_real] at this

/-- DART's `DIM_000002` (composition length) for `RING_000092` (`ℝ[x,y]` completed `I`-adically at
`I = (x²+y²−1)`): `∞`.  The first-stage projection `AdicCompletion.evalOneₐ` is a surjection
`R_92 ↠ R_91 = ℝ[x,y]/(x²+y²−1)`, which has infinite composition length (`R_91_length_eq`), so
neither ring is Artinian.

This does not use `R_92_krullDim_eq` (below) or the power-series isomorphism. -/
@[dart_ring_fact]
theorem R_92_length_eq : Module.length R_92 R_92 = ⊤ :=
  length_self_eq_top_of_surjective
    (R := R_92) (S := R_91) (AdicCompletion.evalOneₐ I_91).toRingHom
    (AdicCompletion.evalOneₐ_surjective I_91) R_91_length_eq

/-- DART's `DIM_000002` (composition length) for `RING_000092`, **right** value: `∞`.
`R_92` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_92_length_op_eq : Module.length R_92ᵐᵒᵖ R_92ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_92]; exact R_92_length_eq

/-- **`ringKrullDim R_92 = 2`** (DART `DIM_000001` for `RING_000092`): `dim R_91⟦T⟧ =
dim R_91 + 1 = 2`. -/
@[dart_ring_fact]
theorem R_92_krullDim_eq : ringClassicalKrullDim R_92 = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  rw [ringKrullDim_eq_of_ringEquiv R_92_equivPowerSeries,
    PowerSeries.ringKrullDim_of_isNoetherianRing,
    ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_91_krullDim_eq)]
  rfl

end DartLean
