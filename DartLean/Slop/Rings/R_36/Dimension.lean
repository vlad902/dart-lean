module

public import DartLean.Slop.Rings.R_36.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_36.Krull
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Dimensions of `RING_000036`, `ℤ + xℚ[x]` -/

open Cardinal Polynomial
open Polynomial

namespace DartLean

/-- **DART's `DIM_000001` for `RING_000036`**: `ringKrullDim (ℤ + xℚ[x]) = 2`.

The chain `0 ⊊ xℚ[x] ⊊ 2ℤ + xℚ[x]` gives `≥ 2`.  For `≤ 2` no `D + M` dimension formula is
needed: a prime containing a nonzero integer is automatically maximal, and the primes containing
no nonzero integer embed into `Spec ℚ[x]` (which is the localization of `ℤ + xℚ[x]` at the
nonzero integers), of dimension `1`.  See `DartLean/Slop/Rings/R_36/Krull.lean`. -/
@[dart_ring_fact]
theorem R_36_krullDim_eq : ringClassicalKrullDim R_36 = 2 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (le_antisymm R_36.R_36_ringKrullDim_le_two R_36.two_le_R_36_ringKrullDim)

/-- `R_36` is not a field: `2` has no inverse. -/
theorem R_36_not_isField : ¬ IsField R_36 := by
  intro hfield
  have hne : (2 : R_36) ≠ 0 := by
    intro h
    have := congrArg (Subtype.val) h
    norm_num at this
  obtain ⟨g, hg⟩ := hfield.mul_inv_cancel hne
  have hval : (2 : Polynomial ℚ) * (g : Polynomial ℚ) = 1 := congrArg Subtype.val hg
  obtain ⟨n, hn⟩ := g.property
  have h0 : (2 : ℚ) * (g : Polynomial ℚ).coeff 0 = 1 := by
    have := congrArg (fun p : Polynomial ℚ => p.coeff 0) hval
    simpa using this
  rw [hn] at h0
  have : (2 : ℚ) * n = 1 := h0
  have hz : (2 : ℤ) * n = 1 := by exact_mod_cast this
  omega

/-! ## `DIM_000005` (weak global dimension) for `RING_000036`, `ℤ + xℚ[x]`

`R_36` is a Bézout domain (`P_68_left_R_36`) that is not a field (`R_36_not_isField`), so its weak
global dimension is `1`: over a Bézout domain a torsion-free module is flat (Stacks 0539), so the
kernel of any free presentation is flat.

Note the *global* dimension of `R_36` is **not** `1` — `R_36` is not hereditary (it is not even
Noetherian; DART records `krull_dim = 2`) — so the hereditary route is unavailable and
`weakGlobalDim_le_one_of_isBezout` is what does the work. -/

end DartLean
