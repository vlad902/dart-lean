module

public import DartLean.Slop.Rings.R_201.Def
public import DartLean.Slop.Rings.R_199.Dimension
public import DartLean.Slop.Dimension.PolynomialGlobalDim
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Polynomial.NoetherianPolynomial
public import DartLean.Slop.Rings.R_201.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`#R_201 = 𝔠`** (DART `DIM_000003`): `R_199[Y]` has the cardinality of `R_199`. -/
@[dart_ring_fact]
theorem R_201_card_eq : Cardinal.mk R_201 = Cardinal.continuum := by
  have : Infinite R_199 :=
    Cardinal.infinite_iff.mpr (by rw [R_199_card_eq]; exact Cardinal.aleph0_le_continuum)
  change Cardinal.mk (Polynomial R_199) = _
  rw [mk_polynomial_eq_of_infinite, R_199_card_eq]

/-- `R_201 = R_199[Y]` is left Noetherian (Hilbert basis theorem, twice). -/
theorem R_201_isNoetherianRing : IsNoetherianRing R_201 := by
  have : IsNoetherianRing (Polynomial (Quaternion ℝ)) := isNoetherianRing_polynomial
  have : IsNoetherianRing R_199 :=
    inferInstanceAs (IsNoetherianRing (Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ))))
  exact isNoetherianRing_polynomial (R := R_199)

/-- **DART's `DIM_000004` (left) for `RING_000201`: `2`.**  `≤ 2`: `R_199` is left hereditary and
`gl.dim S[Y] ≤ gl.dim S + 1` (`globalDimension_polynomial_le`); `≥ 2`: `R_201` is not left
Rickart (`not_P_72_left_R_201`). -/
@[dart_ring_fact]
theorem R_201_globalDimension_eq : globalDimension.{0} R_201 = 2 := by
  refine le_antisymm ?_ (GlobalDimNonReduced.two_le_globalDimension_of_not_P_72_left not_P_72_left_R_201)
  have h := globalDimension_polynomial_le (S := R_199) 1
    ((globalDimension_le_one_iff R_199).mpr P_70_left_R_199)
  exact h

/-- **DART's `DIM_000004` (right) for `RING_000201`: `2`.**  `≤ 2`: `R_199` is right hereditary
(`globalDimension_polynomial_op_le`); `≥ 2`: for the left Noetherian `R_201`, the left global
dimension is at most the right one (`globalDimension_le_globalDimension_op`). -/
@[dart_ring_fact]
theorem R_201_globalDimension_op_eq : globalDimension.{0} R_201ᵐᵒᵖ = 2 := by
  have : IsNoetherianRing R_201 := R_201_isNoetherianRing
  refine le_antisymm ?_ (R_201_globalDimension_eq ▸ globalDimension_le_globalDimension_op R_201)
  exact globalDimension_polynomial_op_le (S := R_199) 1
    ((globalDimension_le_one_iff R_199ᵐᵒᵖ).mpr P_70_right_R_199)

/-- **DART's `DIM_000005` for `RING_000201`: `2`.**  For the left Noetherian `R_201` the weak global
dimension is the global dimension (`globalDimension_eq_weakGlobalDim`). -/
@[dart_ring_fact]
theorem R_201_weakGlobalDim_eq : weakGlobalDim R_201 = 2 := by
  have : IsNoetherianRing R_201 := R_201_isNoetherianRing
  rw [← globalDimension_eq_weakGlobalDim, R_201_globalDimension_eq]

/-- **`DIM_000001` for `RING_000201`: classical Krull dimension `2`.**
`R_201 = M₂(ℍ[X])[Y] ≅ M₂(ℍ[X][Y])` (`matPolyEquivNC`), `dim M₂(A) = dim A`, and
`dim ℍ[X][Y] = 2` (`R_201.ringClassicalKrullDim_eq_two`: primes of `ℍ[X][Y]` contract
strictly monotonically to primes of the centre `ℝ[X][Y]`). -/
@[dart_ring_fact]
theorem R_201_krullDim_eq : ringClassicalKrullDim R_201 = 2 := by
  have e : R_201 ≃+* Matrix (Fin 2) (Fin 2) (Polynomial (Polynomial (Quaternion ℝ))) :=
    (matPolyEquivNC ℝ (Polynomial (Quaternion ℝ)) (n := Fin 2)).toRingEquiv.symm
  rw [ringClassicalKrullDim_eq_of_ringEquiv e, ringClassicalKrullDim_matrix]
  exact R_201.ringClassicalKrullDim_eq_two

@[dart_ring_fact]
theorem R_201_krullDim_op_eq : ringClassicalKrullDim R_201ᵐᵒᵖ = 2 := by
  rw [ringClassicalKrullDim_op]
  exact R_201_krullDim_eq

section
/-- **DART's `DIM_000006` for `RING_000201`**, left: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_201_udim_eq : udim R_201 R_201 = 2 :=
  UDC.udim_polynomial_matrix_of_isUniform (n := Fin 2) R_199.isUniform_left
end

section
/-- **DART's `DIM_000006` for `RING_000201`**, right: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_201_udim_op_eq : udim R_201ᵐᵒᵖ R_201ᵐᵒᵖ = 2 := by
  let φ : R_201ᵐᵒᵖ ≃+* Polynomial (Matrix (Fin 2) (Fin 2) (Polynomial (Quaternion ℝ))ᵐᵒᵖ) :=
    (Polynomial.opRingEquiv R_199).trans
      (Polynomial.mapEquiv (RingEquiv.mopMatrix (m := Fin 2)
        (α := Polynomial (Quaternion ℝ))).symm)
  exact (udim_ringEquiv φ).trans
    (UDC.udim_polynomial_matrix_of_isUniform (n := Fin 2) R_199.isUniform_right)
end

end DartLean
