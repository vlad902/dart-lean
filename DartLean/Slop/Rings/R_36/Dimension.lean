module

public import DartLean.Slop.Rings.R_36.Def
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.Rings.R_7.Dimension
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Rings.R_36.P_generated
public import DartLean.Slop.RingTheorems.T_141
public import DartLean.Slop.RingTheorems.T_186
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

/-! # Dimensions of `RING_000036`, `ℤ + xℚ[x]` -/

open Cardinal Polynomial
open Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_36_card_eq : Cardinal.mk R_36 = ℵ₀ := by
  refine le_antisymm ?_ ?_
  · calc Cardinal.mk R_36 ≤ Cardinal.mk (Polynomial ℚ) :=
          Cardinal.mk_le_of_injective Subtype.val_injective
    _ = ℵ₀ := R_7_card_eq
  · exact Cardinal.infinite_iff.mp inferInstance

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

@[dart_ring_fact]
theorem R_36_weakGlobalDim_eq : weakGlobalDim R_36 = 1 :=
  weakGlobalDim_eq_one_of_isBezout_of_not_isField R_36 R_36_not_isField

/-- DART's `DIM_000002` (composition length) for `RING_000036` (`ℤ + xℚ[x]`): `∞`.

`R_36` is a domain, and `X ∈ R_36` is a nonzero non-unit (a unit of the subring is in particular
a unit of `ℚ[x]`, and `X` is not), so `R_36` is not Artinian (an Artinian domain is a division
ring) and Hopkins–Levitzki gives infinite length.

Note this route is independent of `R_36_krullDim_eq`. -/
@[dart_ring_fact]
theorem R_36_length_eq : Module.length R_36 R_36 = ⊤ := by
  refine length_self_eq_top_of_isDomain (R := R_36)
    (x := ⟨(X : Polynomial ℚ), by simpa using X_pow_mem_R_36 1⟩) ?_ ?_
  · intro h
    exact X_ne_zero (congrArg Subtype.val h)
  · intro hu
    exact Polynomial.not_isUnit_X (R := ℚ) ((Subring.subtype R_36).isUnit_map hu)

/-- DART's `DIM_000002` (composition length) for `RING_000036`, **right** value: `∞`.
`R_36` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_36_length_op_eq : Module.length R_36ᵐᵒᵖ R_36ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_36]; exact R_36_length_eq

/-- DART `DIM_000004` (left) for `RING_000036`: **`2`**.  `R_36` is a countable Bezout domain,
hence semihereditary (`T_186`, `T_141`), so every ideal is a countable union of a chain of
finitely generated projective ideals and has `pd ≤ 1` (`gl.dim ≤ 2`); it is not Noetherian, hence
not Dedekind, hence not hereditary (`gl.dim ≥ 2`). -/
@[dart_ring_fact]
theorem R_36_globalDimension_eq : globalDimension.{0} R_36 = 2 := by
  have : Countable R_36 := Cardinal.mk_le_aleph0_iff.mp R_36_card_eq.le
  exact globalDimension_eq_two_of_countable_of_not_P_111
    (T_141 (T_186.mp P_68_left_R_36).2).1 (not_P_111_of_not_P_64_left not_P_64_left_R_36)

end DartLean
