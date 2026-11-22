module

public import DartLean.Slop.Rings.R_68.Def
public import DartLean.Slop.CommutativeAlgebra.ContinuousMapPrimeChain
public import DartLean.Slop.Rings.R_68.ContinuousMapSepZeroOne

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000068` has a minimal prime strictly below another prime

If every prime of the reduced ring `C(X, ℝ)` were minimal, it would be von Neumann regular
(`CXPrime.exists_eq_mul_sq_of_forall_mem_minimalPrimes`), hence the fibres `{f = 0}`, `{f = 1}`
of every `f` would be separated by clopen sets (`R_68.sepZeroOne_of_vnr`), making `βX`
zero-dimensional (`R_68.isTopologicalBasis_clopens_stoneCech_of_sepZeroOne`) — contrary to the
choice of `X`.  So some prime `Q` is not minimal, and a minimal prime below it gives `P < Q`. -/

namespace R_68

/-- The fibres `{f = 0}`, `{f = 1}` are **not** always clopen-separated in `X`. -/
theorem not_sepZeroOne (prm : R_68.Param.{u}) : ¬ R_68.SepZeroOne prm.X := fun h =>
  prm.beta_not_zeroDim (R_68.isTopologicalBasis_clopens_stoneCech_of_sepZeroOne h)

/-- Some minimal prime of `C(X, ℝ)` lies strictly below a prime. -/
theorem exists_minimalPrimes_lt (prm : R_68.Param.{u}) :
    ∃ P ∈ minimalPrimes C(prm.X, ℝ), ∃ Q : Ideal C(prm.X, ℝ), Q.IsPrime ∧ P < Q := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ Q : Ideal C(prm.X, ℝ), Q.IsPrime → Q ∈ minimalPrimes C(prm.X, ℝ) := by
    intro Q hQ
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q)
    rcases hPQ.lt_or_eq with hlt | heq
    · exact absurd hlt (hcon P hP Q hQ)
    · exact heq ▸ hP
  exact not_sepZeroOne prm (R_68.sepZeroOne_of_vnr
    (CXPrime.exists_eq_mul_sq_of_forall_mem_minimalPrimes hall))

end R_68

end DartLean
