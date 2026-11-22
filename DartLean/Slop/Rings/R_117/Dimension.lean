module

public import DartLean.Slop.Rings.R_117.RatGroupAlgebraLevels
public import DartLean.Slop.Rings.R_117.Def
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Rings.R_117.P_111
public import DartLean.Slop.RingTheorems.T_591
public import DartLean.Slop.RingTheorems.T_462
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_117_card_eq : Cardinal.mk R_117 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_117

/-- DART's recorded classical Krull dimension `1` for `RING_000117`.

`ℚ[ℚ]` is the directed union of the Laurent rings `ℚ[(1/N)ℤ]`, each of Krull dimension one, so a
strict inclusion of primes with nonzero bottom would contract to one in a single `ℚ[X]`
(`R_117.eq_bot_of_lt`); and `ℚ[ℚ]` is not a field because `x - 1` is a nonzero nonunit. -/
@[dart_ring_fact]
theorem R_117_krullDim_eq : ringClassicalKrullDim R_117 = 1 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (R_117.ratGroupAlgebra_ringKrullDim_eq_one)

/-- DART `DIM_000004` (left) for `RING_000117`: **`2`**.  `ℚ[ℚ]` is a countable Bezout domain,
hence semihereditary (`T_462`, `T_591`), so `gl.dim ≤ 2`; it is not Dedekind, hence not hereditary
(`gl.dim ≥ 2`). -/
@[dart_ring_fact]
theorem R_117_globalDimension_eq : globalDimension.{0} R_117 = 2 := by
  have h8 : P_8 R_117 := (inferInstance : IsDomain R_117)
  exact globalDimension_eq_two_of_countable_of_not_P_111
    (T_591 ⟨(T_462.mpr h8).1, P_67_left_R_117⟩) not_P_111_R_117

end DartLean
