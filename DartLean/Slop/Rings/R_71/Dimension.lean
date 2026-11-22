module

public import DartLean.Slop.Rings.R_71.Def
public import DartLean.Slop.Dimension.KrullDimZero
public import DartLean.Slop.Rings.R_71.P_64
public import DartLean.Slop.Rings.R_71.Subsets
public import DartLean.Slop.Dimension.NilpotentLocalWeakGlobalDim
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000071`: **`0`**.  `R_71` is local
with maximal ideal `m₇₁` satisfying `m₇₁³ = 0`, so every element is a unit or nilpotent
(`R_71_isUnit_or_isNilpotent`) and the nilradical is the unique prime.

`R_71` is commutative, so DART's left and right values (both `0`) are the same statement. -/
@[dart_ring_fact]
theorem R_71_krullDim_eq : ringClassicalKrullDim R_71 = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_eq_zero_of_isUnit_or_isNilpotent R_71_isUnit_or_isNilpotent)

/-- DART's `DIM_000002` (composition length) for `RING_000071`: `∞`.  `R_71` is not left Noetherian (`not_P_64_left_R_71`), and an Artinian ring is Noetherian. -/
@[dart_ring_fact]
theorem R_71_length_eq : Module.length R_71 R_71 = ⊤ :=
  length_self_eq_top_of_not_P_64_left not_P_64_left_R_71

/-- DART's `DIM_000002` (composition length) for `RING_000071`, **right** value: `∞`.
`R_71` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_71_length_op_eq : Module.length R_71ᵐᵒᵖ R_71ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_71]; exact R_71_length_eq

/-- **`RING_000071` has Loewy length `3`** (`DIM_000007`, left; the ring is commutative so this is
also the right cell): local with `J = (Xᵢ)`, `J³ = 0` and `m = x₀² ∈ J²` nonzero. -/
@[dart_ring_fact]
theorem R_71_loewyLength_eq : loewyLengthLeft R_71 = 3 := by
  refine loewyLengthLeft_eq_three_of_isLocalRing ?_ ?_
  · rw [R_71_jacobson_eq, ← Ideal.map_pow, eq_bot_iff]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact M_71_pow_three_le_I_71 hw
  · intro h
    have hx : x71 0 ∈ Ring.jacobson R_71 := by
      rw [R_71_jacobson_eq]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)
    have hm : m71 ∈ Ring.jacobson R_71 ^ 2 := Ideal.pow_mem_pow hx 2
    rw [h, Ideal.mem_bot] at hm
    exact R_71_m_ne_zero hm

/-- **`DIM_000005` for `RING_000071`: weak global dimension `∞`.**  `R_71` is local with
`𝔪³ = 0` and `𝔪 ∋ x₀ ≠ 0`; such a ring has infinite weak global dimension
(`NilpotentLocal.weakGlobalDim_eq_top`, minimal free covers and the socle element `m`). -/
@[dart_ring_fact]
theorem R_71_weakGlobalDim_eq : weakGlobalDim R_71 = ⊤ := by
  have hpow : IsLocalRing.maximalIdeal R_71 ^ 3 = ⊥ := by
    rw [eq_bot_iff]
    calc IsLocalRing.maximalIdeal R_71 ^ 3
        ≤ (Ideal.map (Ideal.Quotient.mk I_71) M_71) ^ 3 :=
          Ideal.pow_right_mono maximalIdeal_R_71_le_map_M_71 3
      _ = Ideal.map (Ideal.Quotient.mk I_71) (M_71 ^ 3) := (Ideal.map_pow _ _ _).symm
      _ ≤ ⊥ := by
          rw [Ideal.map_le_iff_le_comap]
          intro y hy
          have := M_71_pow_three_le_I_71 hy
          simpa [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem] using this
  refine NilpotentLocal.weakGlobalDim_eq_top hpow fun hbot => R_71_m_ne_zero ?_
  have hx : x71 0 ∈ IsLocalRing.maximalIdeal R_71 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => R_71_m_ne_zero (by
      have h3 := x71_pow_three 0
      have : x71 0 = 0 := by
        have := hu.pow 3
        rw [h3] at this
        exact absurd this not_isUnit_zero
      rw [← x71_sq 0, this]
      simp)
  rw [hbot, Ideal.mem_bot] at hx
  rw [← x71_sq 0, hx]
  simp

/-- **`DIM_000004` for `RING_000071`: global dimension `∞`** (`w.gl.dim ≤ gl.dim`). -/
@[dart_ring_fact]
theorem R_71_globalDimension_eq : globalDimension.{0} R_71 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_71_weakGlobalDim_eq

end DartLean
