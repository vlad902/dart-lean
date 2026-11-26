module

public import DartLean.Slop.Rings.R_15.Dimension
public import DartLean.Slop.Rings.R_15.Properties
public import DartLean.Slop.Dimension.OsofskyExact

@[expose] public section

/-! # `DIM_000004` for `RING_000015`: `l.gl.dim = r.gl.dim = alephIndex 𝔠 + 1`

`R_15 = End_ℚ(ℚ^{(ℕ)})` is von Neumann regular (`P_14_R_15`) of cardinality `𝔠`
(`R_15_card_eq`).  The coordinate projections `R_15.e S` (`S ⊆ ℕ`) satisfy
`e (S ∩ T) = e S * e T`, `e ∅ = 0`, `e {i} ≠ 0`, so Osofsky's Prop. 5
(`IsNiceFamily.of_boolean_uLift`) gives a nice family of size `𝔠`.  Osofsky's exact value
(`IsNiceFamily.globalDimension_eq_of_vonNeumannRegular`: Theorem A of B. L. Osofsky,
*Homological dimension and cardinality*, Trans. Amer. Math. Soc. 151 (1970) 641–649, with
Cor. 1.4 of B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32 (1968)
315–322) then gives both global dimensions as `n + 1` when `𝔠 = ℵ_n` and `∞` when `𝔠 ≥ ℵ_ω`. -/

namespace DartLean

open Cardinal

/-- The nice family of size `𝔠` in `R_15` (Osofsky's Prop. 5 for the coordinate projections). -/
theorem R_15.isNiceFamily :
    IsNiceFamily (fun X : ULift.{0} (Set ℕ) ↦ R_15.e (indepSet X.down)) :=
  IsNiceFamily.of_boolean_uLift R_15.e R_15.e_inter R_15.e_empty R_15.e_single_ne_zero

/-- **`DIM_000004` (left) for `RING_000015`: `l.gl.dim R_15 = alephIndex 𝔠 + 1`.** -/
@[dart_ring_fact]
theorem R_15_globalDimension_eq :
    globalDimension.{0} R_15 = ((alephIndexENat Cardinal.continuum.{0} + 1 : ℕ∞) : WithBot ℕ∞) := by
  have h := R_15.isNiceFamily.globalDimension_eq_of_vonNeumannRegular P_14_R_15
    (R_15_card_eq.trans mk_uLift_set_nat.symm).le
    (aleph_one_le_continuum.trans_eq mk_uLift_set_nat.symm)
  rwa [mk_uLift_set_nat] at h

/-- **`DIM_000004` (right) for `RING_000015`: `r.gl.dim R_15 = alephIndex 𝔠 + 1`.** -/
@[dart_ring_fact]
theorem R_15_globalDimension_op_eq :
    globalDimension.{0} R_15ᵐᵒᵖ =
      ((alephIndexENat Cardinal.continuum.{0} + 1 : ℕ∞) : WithBot ℕ∞) := by
  have h := R_15.isNiceFamily.globalDimension_op_eq_of_vonNeumannRegular P_14_R_15
    (R_15_card_eq.trans mk_uLift_set_nat.symm).le
    (aleph_one_le_continuum.trans_eq mk_uLift_set_nat.symm)
  rwa [mk_uLift_set_nat] at h

end DartLean
