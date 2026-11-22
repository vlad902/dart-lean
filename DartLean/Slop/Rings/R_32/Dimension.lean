module

public import DartLean.Slop.Rings.R_32.Properties
public import DartLean.Slop.Rings.R_32.UdimEmbedProd
public import DartLean.Slop.Rings.R_32.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Rings.R_32.P_118
public import DartLean.Slop.RingTheorems.T_100114
public import Mathlib.Algebra.Polynomial.Cardinal

@[expose] public section

open Cardinal Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_32_card_eq : Cardinal.mk R_32 = ℵ₀ := by
  dsimp [R_32]
  apply le_antisymm
  · calc Cardinal.mk (Polynomial ℤ ⧸ R_32_ideal) ≤ Cardinal.mk (Polynomial ℤ) :=
          Cardinal.mk_le_of_surjective Ideal.Quotient.mk_surjective
      _ = ℵ₀ := by rw [Polynomial.cardinalMk_eq_max, max_eq_right Cardinal.mk_le_aleph0]
  · calc ℵ₀ = Cardinal.mk ℤ := Cardinal.mk_int.symm
      _ ≤ Cardinal.mk R_32 :=
          Cardinal.mk_le_of_injective (f := fun n : ℤ => Ideal.Quotient.mk R_32_ideal (C n))
            (fun a b hab => by
              have := congrArg R_32_toPairQuot hab
              rw [R_32_toPairQuot_mk, R_32_toPairQuot_mk] at this
              simpa using congrArg Prod.fst this)

/-- DART's `DIM_000002` (composition length) for `RING_000032` (`ℤ[x]/(x²-1)`): `∞`.
Evaluation at `x = 1` is a surjection `R_32 ↠ ℤ` (`R_32_evalAt_surjective`), and `ℤ` has infinite
composition length, so neither ring is Artinian. -/
@[dart_ring_fact]
theorem R_32_length_eq : Module.length R_32 R_32 = ⊤ :=
  length_self_eq_top_of_surjective (R_32_evalAt 1 (by norm_num))
    (R_32_evalAt_surjective 1 (by norm_num)) length_int_eq_top

/-- DART's `DIM_000002` (composition length) for `RING_000032`, **right** value: `∞`.
`R_32` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_32_length_op_eq : Module.length R_32ᵐᵒᵖ R_32ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_32]; exact R_32_length_eq

/-- `x ∈ R_32` is integral over `ℤ`: it is a root of the monic `X² - 1`. -/
theorem R_32_isIntegral_X : IsIntegral ℤ (Ideal.Quotient.mk R_32_ideal (X : Polynomial ℤ)) := by
  refine ⟨X ^ 2 - 1, monic_X_pow_sub_C 1 two_ne_zero, ?_⟩
  rw [← Polynomial.aeval_def]
  have h : Ideal.Quotient.mk R_32_ideal (X ^ 2 - 1 : Polynomial ℤ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  simpa using h

/-- `R_32 = ℤ[x]/(x² - 1)` is integral over `ℤ`. -/
instance R_32_isIntegral : Algebra.IsIntegral ℤ R_32 := by
  refine ⟨fun r => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using Polynomial.induction_on with
  | C a =>
      have : Ideal.Quotient.mk R_32_ideal (C a) = algebraMap ℤ R_32 a := by simp
      rw [this]
      exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact ih.mul R_32_isIntegral_X

/-- `ℤ → R_32` is injective (evaluation at `x = 1` is a retraction). -/
instance R_32_faithfulSMul : FaithfulSMul ℤ R_32 := by
  refine (faithfulSMul_iff_algebraMap_injective ℤ R_32).mpr fun a b hab => ?_
  have h := congrArg (R_32_evalAt 1 (by norm_num)) hab
  simpa [← Ideal.Quotient.mk_algebraMap, R_32_evalAt_mk] using h

/-- DART's `DIM_000001` (Krull dimension) for `RING_000032` (`ℤ[x]/(x²-1)`): **`1`**.
`R_32` is an injective integral extension of `ℤ`, so it has the Krull dimension of `ℤ`. -/
@[dart_ring_fact]
theorem R_32_krullDim_eq : ringClassicalKrullDim R_32 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := ℤ) (S := R_32)]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField

/-- The right-hand cell: `ringClassicalKrullDim` is left/right symmetric. -/
@[dart_ring_fact]
theorem R_32_krullDim_op_eq : ringClassicalKrullDim R_32ᵐᵒᵖ = 1 := by
  rw [ringClassicalKrullDim_op]
  exact R_32_krullDim_eq

/-- **`udim R_32 = 2`** (`DIM_000006`): `R_32 = ℤ[x]/(x²-1) ↪ ℤ × ℤ` (evaluation at `1` and `-1`)
contains `(2, 0)` and `(0, -2)`, so `R_32` is the essential sum of the two uniform ideals
`{r | r(-1) = 0}` and `{r | r(1) = 0}` (`R_32.udim_eq_two`).  The ring is commutative,
so this is also the right cell. -/
@[dart_ring_fact]
theorem R_32_udim_eq : udim R_32 R_32 = 2 := by
  refine R_32.udim_eq_two (ι := R_32_toPairQuot) R_32_toPairQuot_injective ?_ ?_
  · refine ⟨Ideal.Quotient.mk R_32_ideal (Polynomial.X + 1), ?_⟩
    rw [R_32_toPairQuot_mk]
    simp
  · refine ⟨Ideal.Quotient.mk R_32_ideal (Polynomial.X - 1), ?_⟩
    rw [R_32_toPairQuot_mk]
    simp

/-- `R_32` is not regular: regular ⟹ normal (`T_100114`), and `R_32` is not normal. -/
@[dart_ring_property]
theorem not_P_116_R_32 : ¬ P_116 R_32 := fun h => not_P_118_R_32 (T_100114 h)

/-- DART `DIM_000004` (left) for `RING_000032`: **`∞`**.  A commutative Noetherian ring that is
not regular has infinite global dimension (Serre). -/
@[dart_ring_fact]
theorem R_32_globalDimension_eq : globalDimension.{0} R_32 = ⊤ := by
  have : IsNoetherianRing R_32 := P_64_left_R_32
  exact globalDimension_eq_top_of_not_P_116 not_P_116_R_32

/-- DART `DIM_000005` for `RING_000032`: **`∞`** (Noetherian, so `w.gl.dim = gl.dim`). -/
@[dart_ring_fact]
theorem R_32_weakGlobalDim_eq : weakGlobalDim R_32 = ⊤ := by
  have : IsNoetherianRing R_32 := P_64_left_R_32
  exact weakGlobalDim_eq_top_of_not_P_116 not_P_116_R_32

end DartLean
