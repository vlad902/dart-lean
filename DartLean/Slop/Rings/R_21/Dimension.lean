module

public import DartLean.Slop.Rings.R_21.Def
public import DartLean.Slop.Rings.R_109.Cardinality
public import DartLean.Slop.OreExtension.SkewPolynomialKrullDimOne
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist

@[expose] public section

namespace DartLean

open Multiplicative

/-- **DART's recorded cardinality `ℵ₀` for `RING_000021`.**  `k[x;σ]` is a skew monoid algebra
over `k` and `Multiplicative ℕ`, both countable (`countable_skewMonoidAlgebra`), and infinite:
the monomials `X^n` are pairwise distinct, their support being `{n}`
(`SkewPolynomial.support_X_pow`). -/
@[dart_ring_fact]
theorem R_21_card_eq (prm : R_21.Param.{u}) : Cardinal.mk (R_21 prm) = Cardinal.aleph0 := by
  have hc : Countable (R_21 prm) := by
    change Countable (SkewPolynomial prm.k)
    have : Countable (Multiplicative ℕ) := inferInstanceAs (Countable ℕ)
    exact countable_skewMonoidAlgebra
  have hi : Infinite (R_21 prm) := by
    change Infinite (SkewPolynomial prm.k)
    refine Infinite.of_injective (fun n : ℕ => (SkewPolynomial.X ^ n : SkewPolynomial prm.k)) ?_
    intro a b h
    have h2 := congrArg SkewPolynomial.support h
    rwa [SkewPolynomial.support_X_pow, SkewPolynomial.support_X_pow,
      Finset.singleton_injective.eq_iff] at h2
  exact Cardinal.mk_eq_aleph0 _

/-- **Classical Krull dimension of `RING_000021`: `1`**, for every parameter.  The primes of
`k[x; σ]` are exactly `0` and `k[x; σ]·x` because `σ` is not surjective
(`SkewKrullOne.ringClassicalKrullDim_eq_one_of_not_surjective`; this holds for a noncommutative
`k` too). -/
@[dart_ring_fact]
theorem R_21_krullDim_eq (prm : R_21.Param.{u}) :
    ringClassicalKrullDim (R_21 prm) = 1 := by
  change ringClassicalKrullDim (SkewPolynomial prm.k) = 1
  refine SkewKrullOne.ringClassicalKrullDim_eq_one_of_not_surjective ?_
  rw [phi_powersMulSemiringAction]
  exact R_21.param_σ_not_surjective prm

end DartLean
