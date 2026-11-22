module

public import DartLean.Slop.Rings.R_221.Coord
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.PID
public import TauCeti.RingTheory.KrullDimension.Integral

@[expose] public section

namespace DartLean

namespace R_221

/-- Every periodic sequence `x` of period `n` is a root of the monic `∏_{i<n} (X - xᵢ)`, so
`R_221` is integral over `ℤ`. -/
theorem isIntegral (x : R_221) : IsIntegral ℤ x := by
  obtain ⟨n, hn, hx⟩ := x.property
  refine ⟨∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (x.val i)),
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _, ?_⟩
  rw [← Polynomial.aeval_def, map_prod]
  refine eq_zero_of_ev fun j => ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (i := j % n) (Finset.mem_range.mpr (Nat.mod_lt _ hn)) ?_
  simp only [map_sub, Polynomial.aeval_X, eq_intCast, map_intCast]
  rw [level_apply_mod (n := n) hx j]
  simp

instance : Algebra.IsIntegral ℤ R_221 := ⟨isIntegral⟩

instance : FaithfulSMul ℤ R_221 :=
  (faithfulSMul_iff_algebraMap_injective ℤ R_221).mpr fun a b h => by
    simpa using congrArg (ev 0) h

end R_221

/-- **`#R_221 = ℵ₀`** (DART `DIM_000003`; not recorded in DaRT): countable and infinite. -/
@[dart_ring_fact]
theorem R_221_card_eq : Cardinal.mk R_221 = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 R_221

/-- **`dim R_221 = 1`** (DART `DIM_000001`, recorded unknown in DaRT): `R_221` is an integral
extension of `ℤ`. -/
@[dart_ring_fact]
theorem R_221_krullDim_eq : ringClassicalKrullDim R_221 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim,
    TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := ℤ),
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]

end DartLean
