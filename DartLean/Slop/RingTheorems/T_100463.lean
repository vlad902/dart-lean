module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.Annihilators.CommAlgebraSubsets

@[expose] public section

universe u

namespace DartLean

/-! # `T_100463` — a commutative uniform ring has singular ideal = zero divisors

**Citation.**  None: the rule is the three definitions unfolded.  DaRT's `PROP_000105` (uniform)
*is* "every nonzero ideal is essential"; `x` is in the singular ideal iff `ann(x)` is essential;
`x` is a zero divisor iff `ann(x) ≠ 0`.  In a uniform (in particular nontrivial) ring an ideal is
essential iff it is nonzero, which is the only step, and it is again the definition (an essential
ideal of a nontrivial ring meets `R`, so it is nonzero).

**Statement vs entry:** as proposed; one equation covers both rows.  Not generalized to
noncommutative rings: there left uniformity only identifies `Z(_R R)` with the elements `x` having
`r x = 0` for some `r ≠ 0`, while DaRT's (and Mathlib's) zero divisors are the elements that are
*not* two-sided regular.

**Side convention.**  `P_105.left R` is uniformity of `R` as a left module over itself (side `2`);
`singularIdeal R` is the left singular ideal `SUBSET_000006`, `zeroDivisors R` the complement of
`nonZeroDivisors R` (`SUBSET_000009`). -/

variable {R : Type u} [Ring R]

/-- **T_100463**: in a commutative uniform ring the (left) singular ideal is the set of zero
divisors. -/
@[dart_ring_theorem]
theorem T_100463 : P_1 R ∧ P_105.left R → (singularIdeal R : Set R) = zeroDivisors R := by
  rintro ⟨h1, _, hu⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ h1
  ext x
  exact mem_singularIdeal_iff_mem_zeroDivisors_of_uniform hu x

end DartLean
