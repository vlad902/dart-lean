module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_198.Def
public import Mathlib.Analysis.Real.Cardinality
public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.OreExtension.SkewPolynomialPID
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Dimension.GlobalDimPID
public import DartLean.RingProperties.P_84.Def

@[expose] public section

/-! # `R_198`: ring-property facts

Proofs of `P_m` facts about `R_198` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000198 = ℍ[X]` lacks stable range 1 (`PROP_000027`)

The unimodular pair `(X, 1 + X²)` (witnessed by `-X`): for any `y`, `X + y(1 + X²)` is not a unit
of `ℍ[X]`.  Units of `ℍ[X]` have degree `0` (`ℍ` is a division ring, so degrees add); if `y = 0`
the element is `X` of degree `1`, and otherwise `y(1 + X²)` has degree `deg y + 2 ≥ 2 > 1`. -/

/-- `PROP_000027` (stable range 1) fails for `RING_000198`. -/
@[dart_ring_property]
theorem not_P_27_R_198 : ¬ P_27 R_198 := by
  refine StableRangeRefute.not_isStableRange1_of_witness (R := Polynomial (Quaternion ℝ))
    Polynomial.X (1 + Polynomial.X ^ 2) (-Polynomial.X) (by noncomm_ring) fun y hy => ?_
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit hy
  by_cases hy0 : y = 0
  · subst hy0
    simp at h0
  · have h2 : (1 + Polynomial.X ^ 2 : Polynomial (Quaternion ℝ)).natDegree = 2 := by
      rw [add_comm]; exact Polynomial.natDegree_X_pow_add_C (n := 2) (r := 1)
    have h3 : (y * (1 + Polynomial.X ^ 2)).natDegree = y.natDegree + 2 := by
      rw [Polynomial.natDegree_mul hy0 (by intro h; rw [h] at h2; simp at h2), h2]
    have h4 : (Polynomial.X : Polynomial (Quaternion ℝ)).natDegree <
        (y * (1 + Polynomial.X ^ 2)).natDegree := by
      rw [h3, Polynomial.natDegree_X]; omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h4, h3] at h0
    omega

end

section

/-- DART records `ℍ[X]` as satisfying `P_65` (domain + PID) on the left. `IsDomain` is immediate.
`IsPrincipalIdealRing R_198` (every left ideal is principal) comes from the left-quotient division
algorithm `Polynomial.exists_leftDiv`, feeding into `isPrincipalIdealRing_of_leftDiv`. -/
@[dart_ring_property]
theorem P_65_left_R_198 : P_65.left R_198 := by
  dsimp [P_65, R_198, RingProperty.left]
  exact ⟨inferInstance, Polynomial.isPrincipalIdealRing (Quaternion ℝ)⟩

/-- DART records `ℍ[X]` as satisfying `P_65` (domain + PID) on the right. `IsDomain` is immediate.
`IsPrincipalIdealRing R_198ᵐᵒᵖ` (every right ideal is principal) comes from the right-quotient
division algorithm, feeding into `isPrincipalIdealRing_of_leftDiv`. `R_198` is noncommutative, so
this is a genuinely separate proof from `P_65_left_R_198`: the `RingEquiv.toOpposite` transfer
used for commutative rings does not apply. -/
@[dart_ring_property]
theorem P_65_right_R_198 : P_65.right R_198 := by
  dsimp [P_65, R_198, RingProperty.right]
  exact ⟨inferInstance, Polynomial.isPrincipalIdealRing_op (Quaternion ℝ)⟩

end

section

/-! ### `PROP_000070` (hereditary) for `RING_000198`, `ℍ[X]`

`ℍ[X]` is a principal ideal domain on both sides (`P_65_left_R_198`/`P_65_right_R_198`, from the
left and right division algorithms over a division ring), and over a one-sided PID every one-sided
ideal `R ∙ a` is free, hence projective (`projective_ideal_of_isPrincipalIdealRing'`). -/

@[dart_ring_property]
theorem P_70_left_R_198 : P_70.left R_198 := P_70_left_of_P_65_left P_65_left_R_198

@[dart_ring_property]
theorem P_70_right_R_198 : P_70.right R_198 := P_70_left_of_P_65_left P_65_right_R_198

end

section

/-! ### `RING_000198 = ℍ[X]` is not left duo (`PROP_000084`)

The left ideal `ℍ[X]·(X - i)` is not two-sided: `(X - i)·j = jX - k` is not of the form
`c·(X - i)`.  (Degrees force `c` to be a constant, and then comparing coefficients gives
`ji = ij`, false in `ℍ`.) -/

/-- `PROP_000084` (duo) fails for `RING_000198` on the left. -/
@[dart_ring_property]
theorem not_P_84_left_R_198 : ¬ P_84.left R_198 := by
  intro h
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hij : qj * qi ≠ qi * qj := by
    intro h
    have := congrArg QuaternionAlgebra.imK h
    simp [qi, qj] at this
    norm_num at this
  have hI : (Ideal.span {Polynomial.X - Polynomial.C qi} : Ideal (Polynomial (Quaternion ℝ))).IsTwoSided :=
    h _
  have hmem : (Polynomial.X - Polynomial.C qi) * Polynomial.C qj ∈
      (Ideal.span {Polynomial.X - Polynomial.C qi} : Ideal (Polynomial (Quaternion ℝ))) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hne : (Polynomial.X - Polynomial.C qi) * Polynomial.C qj ≠ 0 := by
    intro h0
    have := congrArg (fun p => (p.coeff 1).imJ) h0
    simp [qj] at this
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hne (by rw [← hc]; simp)
  have hX0 : (Polynomial.X - Polynomial.C qi : Polynomial (Quaternion ℝ)) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 1) h0
    simp at this
  have hdeg := congrArg Polynomial.natDegree hc
  rw [Polynomial.natDegree_mul hc0 hX0, Polynomial.natDegree_mul hX0
    (by intro h0; apply hne; rw [h0]; simp), Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_C] at hdeg
  have hcC : c = Polynomial.C (c.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have e1 := congrArg (fun p => p.coeff 1) hc
  have e0 := congrArg (fun p => p.coeff 0) hc
  rw [hcC] at e1 e0
  have e1' : c.coeff 0 = qj := by simpa using e1
  have e0' : c.coeff 0 * qi = qi * qj := by simpa using e0
  apply hij
  rw [e1'] at e0'
  exact e0'

end

section

@[dart_ring_property]
theorem not_P_149_R_198 : ¬ P_149 R_198 := by
  dsimp [P_149, R_198]
  intro h
  have hinj : Function.Injective (fun r : ℝ => Polynomial.C (⟨r, 0, 0, 0⟩ : Quaternion ℝ)) := by
    intro a b hab
    have hc := Polynomial.C_injective hab
    simpa using congrArg QuaternionAlgebra.re hc
  have hcr : Countable ℝ := @Function.Injective.countable _ _ h _ hinj
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcr)

end

end DartLean
