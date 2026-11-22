module

public import DartLean.Slop.Rings.R_45.Def

@[expose] public section

namespace DartLean

open Multiplicative

/-- **DART's recorded cardinality `ℵ₀` for `RING_000045`.**  `k[x,x⁻¹;σ]` is a skew monoid
algebra over `k` and `Multiplicative ℤ`, both countable (`countable_skewMonoidAlgebra`), and
infinite: the monomials `T^n`, `n : ℤ`, are pairwise distinct by `SkewLaurent.deg` (same argument
as `R_109_infinite`). -/
@[dart_ring_fact]
theorem R_45_card_eq (prm : R_45.Param.{u}) : Cardinal.mk (R_45 prm) = Cardinal.aleph0 := by
  have hc : Countable (R_45 prm) := by
    change Countable (SkewLaurent prm.k)
    have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
    exact countable_skewMonoidAlgebra
  have hi : Infinite (R_45 prm) := by
    change Infinite (SkewLaurent prm.k)
    exact Infinite.of_injective (fun n : ℤ => (SkewLaurent.T n : SkewLaurent prm.k))
      (fun a b h => by simpa using congrArg SkewLaurent.deg h)
  exact Cardinal.mk_eq_aleph0 _

end DartLean
