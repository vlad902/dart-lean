module

public import DartLean.Slop.Rings.R_57.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.SetTheory.Cardinal.Continuum
public import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim

@[expose] public section

/-!
# Dimensions of `R_57 = ∏_ℕ 𝔽₂`

Cardinality, Krull dimension, composition length and global dimension.
-/

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_57_card_eq : Cardinal.mk R_57 = 𝔠 := by
  dsimp [R_57]
  rw [Cardinal.mk_arrow]
  simp [Cardinal.two_power_aleph0]

section

/-! ## `RING_000057` (`∏_ℕ 𝔽₂`): global dimension `≥ 2` on both sides

ZFC lower bound (`two_le_globalDimension_pi`): the coordinate indicators `1_S` form a `Set ℕ`-indexed
Boolean family of idempotents, so by B. L. Osofsky, *Homological dimension and cardinality*, Trans.
Amer. Math. Soc. 151 (1970) 641–649, Theorem A at `ℵ₁` (Osofsky's ultrafilter ideal,
`BooleanIdempotents.not_projective`) some left ideal is not projective.  The exact value is `n + 1`
when `2^ℵ₀ = ℵₙ` (op. cit. §3.3), so it is independent of ZFC. -/

/-- **`2 ≤ l.gl.dim R_57`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_57 : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_57 :=
  two_le_globalDimension_pi (ZMod 2)

/-- **`2 ≤ r.gl.dim R_57`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_57_op : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_57ᵐᵒᵖ :=
  two_le_globalDimension_pi_op (ZMod 2)

end

end DartLean
