module

public import DartLean.Slop.Rings.R_58.Dimension
public import DartLean.Slop.Dimension.OsofskyExact
public import DartLean.Slop.Rings.R_58.Properties

@[expose] public section

/-! # `DIM_000004` for `RING_000058`: `l.gl.dim = r.gl.dim = alephIndex 𝔠 + 1`

`R_58 = R_15 / (finite rank)` is von Neumann regular (`P_14_R_58`) of cardinality `𝔠`
(`R_58_card_eq`).  The block projections `R_58.Hereditary.e S` (the projection onto
`{n | (unpair n).1 ∈ S}`, which has infinite rank for `S ≠ ∅`) satisfy `e (S ∩ T) = e S * e T`,
`e ∅ = 0`, `e {i} ≠ 0`, so Osofsky's Prop. 5 (`IsNiceFamily.of_boolean_uLift`) gives a nice family
of size `𝔠`, and Osofsky's exact value (`IsNiceFamily.globalDimension_eq_of_vonNeumannRegular`:
Theorem A of B. L. Osofsky, *Homological dimension and cardinality*, Trans. Amer. Math. Soc. 151
(1970) 641–649, with Cor. 1.4 of B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya
Math. J. 32 (1968) 315–322) gives both global dimensions as `n + 1` when `𝔠 = ℵ_n` and `∞` when
`𝔠 ≥ ℵ_ω`. -/

namespace DartLean

open Cardinal

/-- The nice family of size `𝔠` in `R_58` (Osofsky's Prop. 5 for the block projections). -/
theorem R_58.isNiceFamily :
    IsNiceFamily (fun X : ULift.{0} (Set ℕ) ↦ R_58.Hereditary.e (indepSet X.down)) :=
  IsNiceFamily.of_boolean_uLift R_58.Hereditary.e R_58.Hereditary.e_inter
    R_58.Hereditary.e_empty R_58.Hereditary.e_single_ne_zero

/-- **`DIM_000004` (left) for `RING_000058`: `l.gl.dim R_58 = alephIndex 𝔠 + 1`.** -/
@[dart_ring_fact]
theorem R_58_globalDimension_eq :
    globalDimension.{0} R_58 = ((alephIndexENat Cardinal.continuum.{0} + 1 : ℕ∞) : WithBot ℕ∞) := by
  have h := R_58.isNiceFamily.globalDimension_eq_of_vonNeumannRegular P_14_R_58
    (R_58_card_eq.trans mk_uLift_set_nat.symm).le
    (aleph_one_le_continuum.trans_eq mk_uLift_set_nat.symm)
  rwa [mk_uLift_set_nat] at h

/-- **`DIM_000004` (right) for `RING_000058`: `r.gl.dim R_58 = alephIndex 𝔠 + 1`.** -/
@[dart_ring_fact]
theorem R_58_globalDimension_op_eq :
    globalDimension.{0} R_58ᵐᵒᵖ =
      ((alephIndexENat Cardinal.continuum.{0} + 1 : ℕ∞) : WithBot ℕ∞) := by
  have h := R_58.isNiceFamily.globalDimension_op_eq_of_vonNeumannRegular P_14_R_58
    (R_58_card_eq.trans mk_uLift_set_nat.symm).le
    (aleph_one_le_continuum.trans_eq mk_uLift_set_nat.symm)
  rwa [mk_uLift_set_nat] at h

end DartLean
