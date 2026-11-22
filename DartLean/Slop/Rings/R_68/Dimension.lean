module

public import DartLean.Slop.Rings.R_68.NonMinimalPrime
public import DartLean.Slop.Dimension.MinimalPrimeChainTop
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

universe u

/-- **`DIM_000001` for `RING_000068`: classical Krull dimension `∞`**, for every parameter.
Some minimal prime of `C(X, ℝ)` lies strictly below another prime (`R_68.exists_minimalPrimes_lt`:
otherwise `C(X)` would be von Neumann regular and `X` would separate zero sets by clopens, making
`βX` zero-dimensional), and in `C(X, ℝ)` no prime covers a minimal prime, so there is an infinite
descending chain of primes (`CXPrime.ringKrullDim_eq_top_of_lt`; Gillman–Jerison, *Rings of
Continuous Functions*, 14.8–14.9). -/
@[dart_ring_fact]
theorem R_68_krullDim_eq (prm : R_68.Param.{u}) :
    ringClassicalKrullDim (R_68 prm) = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  obtain ⟨P, hP, Q, hQ, hlt⟩ := R_68.exists_minimalPrimes_lt prm
  exact CXPrime.ringKrullDim_eq_top_of_lt hP hQ hlt

end DartLean
