module

public import DartLean.Slop.Rings.R_100088.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import DartLean.Slop.Framework.RingRelationMeta
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_155` (Armendariz) -/

namespace DartLean

open Polynomial

/-- **`MP_14` (power series rings) fails for `PROP_000155` (Armendariz).**  DART-unrecorded.
Witness: the commutative ring `R = ℚ[a₀, a₁, …]/(𝔞³ + (Σ_{i+j=n} aᵢaⱼ)ₙ)` of N. K. Kim, K. H. Lee
and Y. Lee, *Power series rings satisfying a zero divisor property*, Comm. Algebra **34** (2006)
2205–2218, Example 2.4, modelled as `KLLRing`.  It is Armendariz (`P_155_KLLRing`, proved here;
the paper states it without proof), while in `R⟦X⟧` the series `p = Σ aᵢXⁱ` and `q = p(-X)` satisfy
`p² = q² = 0 ≠ pq`, so `(p + qY)(p - qY) = 0` refutes Armendariz for `R⟦X⟧`
(`not_P_155_powerSeries_KLLRing`). -/
@[dart_metaproperty]
theorem not_MP_14_P_155.{u} : ¬ MP_14.{u} P_155 :=
  PowerSeriesOf.not_MP_14 (A := PowerSeries KLLRing) (B := KLLRing) ⟨RingEquiv.refl _⟩
    (P_155.ulift_iff.mpr KLLRing.P_155_KLLRing)
    (fun h => KLLRing.not_P_155_powerSeries_KLLRing (P_155.ulift_iff.mp h))

end DartLean
