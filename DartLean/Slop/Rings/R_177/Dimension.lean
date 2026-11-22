module

public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Data.Rat.Encodable
public import Mathlib.SetTheory.Cardinal.Continuum
public import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim

@[expose] public section

namespace DartLean

open Cardinal

@[dart_ring_fact]
theorem R_177_card_eq : Cardinal.mk R_177 = 𝔠 := by
  dsimp [R_177]
  rw [Cardinal.mk_arrow]
  simp [Cardinal.aleph0_power_aleph0]

section

/-! ## `RING_000177` (`∏_ℕ ℚ`): global dimension `≥ 2` on both sides

ZFC lower bound (`two_le_globalDimension_pi`): the coordinate indicators `1_S` form a `Set ℕ`-indexed
Boolean family of idempotents, so by B. L. Osofsky, *Homological dimension and cardinality*, Trans.
Amer. Math. Soc. 151 (1970) 641–649, Theorem A at `ℵ₁` (Osofsky's ultrafilter ideal,
`BooleanIdempotents.not_projective`) some left ideal is not projective.  The exact value is `n + 1`
when `2^ℵ₀ = ℵₙ` (op. cit. §3.3), so it is independent of ZFC. -/

/-- **`2 ≤ l.gl.dim R_177`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_177 : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_177 :=
  two_le_globalDimension_pi ℚ

/-- **`2 ≤ r.gl.dim R_177`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_177_op : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_177ᵐᵒᵖ :=
  two_le_globalDimension_pi_op ℚ

end

end DartLean
