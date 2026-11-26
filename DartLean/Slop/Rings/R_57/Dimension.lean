module

public import DartLean.Slop.Rings.R_57.Def
public import Mathlib.SetTheory.Cardinal.Continuum
public import DartLean.Slop.Dimension.OsofskyExact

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

/-! ## `RING_000057` (`∏_ℕ 𝔽₂`): global dimension `alephIndex 𝔠 + 1`

B. L. Osofsky, *Homological dimension and cardinality*, Trans. Amer. Math. Soc. 151 (1970)
641–649, §3.3 (`globalDimension_pi_eq`): a countable product of division rings of cardinality
`≤ 𝔠` has left global dimension `alephIndexENat 𝔠 + 1`, i.e. `n + 1` when `2^ℵ₀ = ℵₙ` and `∞`
when `2^ℵ₀ ≥ ℵ_ω`. -/

/-- **`DIM_000004` (left) for `RING_000057`: `l.gl.dim R_57 = alephIndex 𝔠 + 1`.** -/
@[dart_ring_fact]
theorem R_57_globalDimension_eq :
    globalDimension.{0} R_57 = ((alephIndexENat Cardinal.continuum.{0} + 1 : ℕ∞) : WithBot ℕ∞) :=
  globalDimension_pi_eq (fun _ : ℕ ↦ ZMod 2) fun _ ↦
    Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum

end DartLean
