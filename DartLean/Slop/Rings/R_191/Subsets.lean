module

public import DartLean.Slop.Rings.R_191.Def
public import DartLean.Slop.Rings.R_190.Subsets
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.Matrix.SkewMatrixSubsets
public import DartLean.Slop.Matrix.MatrixTwoConnected
public import DartLean.Slop.Rings.R_190.P_156

@[expose] public section

namespace DartLean

variable {prm : R_191.Param}

/-- **The Jacobson radical of `M₂(R_190)`**: `J(Mₙ(R)) = Mₙ(J(R))`, so a matrix lies in `J` iff
every entry lies in `J(R_190) = ker augQ_190`. -/
theorem R_191_mem_jacobson_iff (x : (R_191 prm)) :
    x ∈ Ring.jacobson (R_191 prm) ↔ ∀ i j, augQ_190 prm ((x : Matrix (Fin 2) (Fin 2) (R_190 prm)) i j) = 0 := by
  change x ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) (R_190 prm)) ↔ _
  rw [ring_jacobson_matrix, Ideal.mem_matrix, R_190_jacobson_eq]
  simp only [RingHom.mem_ker]

/-- `Ring.jacobson (R_191 prm)` as a set (`R_191_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_191_jacobson_eq :
    (Ring.jacobson (R_191 prm) : Set ((R_191 prm))) =
      {x : (R_191 prm) | ∀ i j, augQ_190 prm ((x : Matrix (Fin 2) (Fin 2) (R_190 prm)) i j) = 0} :=
  Set.ext fun y => R_191_mem_jacobson_iff (x := y)

/-- A matrix over `R_190` is a unit iff its reduction along `augQ_190 : R_190 ↠ ℚ(t)` has nonzero
determinant. -/
theorem R_191_mem_units_iff (x : (R_191 prm)) :
    x ∈ units (R_191 prm) ↔ ((x : Matrix (Fin 2) (Fin 2) (R_190 prm)).map (augQ_190 prm)).det ≠ 0 := by
  change IsUnit (x : Matrix (Fin 2) (Fin 2) (R_190 prm)) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det_map_of_ker_le_jacobson (augQ_190 prm) (augQ_190_surjective prm)
    (fun M hM => (R_191_mem_jacobson_iff M).mpr fun i j => by
      simpa using congrFun (congrFun hM i) j), isUnit_iff_ne_zero]

/-- `units (R_191 prm)` as a set (`R_191_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_191_units_eq :
    (units (R_191 prm) : Set ((R_191 prm))) =
      {x : (R_191 prm) | ((x : Matrix (Fin 2) (Fin 2) (R_190 prm)).map (augQ_190 prm)).det ≠ 0} :=
  Set.ext fun y => R_191_mem_units_iff (x := y)

namespace R_191

open _root_.Matrix

/-- A `2 × 2` matrix over a field is nilpotent iff its trace and determinant vanish. -/
theorem isNilpotent_iff_of_field {K : Type*} [Field K] (B : Matrix (Fin 2) (Fin 2) K) :
    IsNilpotent B ↔ B.trace = 0 ∧ B.det = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    have hdet : B.det = 0 := by
      have := congrArg Matrix.det hk
      rw [Matrix.det_pow] at this
      by_cases hk0 : k = 0
      · subst hk0
        simp at hk
      · rw [Matrix.det_zero] at this
        exact pow_eq_zero_iff hk0 |>.mp this
    refine ⟨?_, hdet⟩
    have hB2 : B * B = B.trace • B := by
      rw [MatrixTwoConn.mul_self_eq B, hdet, zero_smul, sub_zero]
    have hpow : ∀ m : ℕ, B ^ (m + 1) = B.trace ^ m • B := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, smul_mul_assoc, hB2, smul_smul, ← pow_succ]
    have hBk : B ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
    rw [hpow] at hBk
    by_contra ht
    have hB0 : B = 0 := (smul_eq_zero.mp hBk).resolve_left (pow_ne_zero _ ht)
    exact ht (by rw [hB0, Matrix.trace_zero])
  · rintro ⟨ht, hd⟩
    exact ⟨2, by rw [sq, MatrixTwoConn.mul_self_eq, ht, hd, zero_smul, zero_smul, sub_zero]⟩

/-- Over `R_190`, a matrix is nilpotent iff its reduction to `M₂(ℚ(t))` is: the kernel
`M₂(ker augQ_190)` is nil (`isNilpotent_matrix_of_augQ_eq_zero_190`). -/
theorem isNilpotent_iff (A : Matrix (Fin 2) (Fin 2) (R_190 prm)) :
    IsNilpotent A ↔ IsNilpotent ((augQ_190 prm).mapMatrix A) := by
  refine ⟨fun h => h.map _, fun ⟨k, hk⟩ => ?_⟩
  obtain ⟨m, hm⟩ := isNilpotent_matrix_of_augQ_eq_zero_190 (A ^ k) fun i j => by
    have := congrFun (congrFun hk i) j
    rwa [← map_pow] at this
  exact ⟨k * m, by rw [pow_mul, hm]⟩

theorem mem_nonZeroDivisors_iff (A : Matrix (Fin 2) (Fin 2) (R_190 prm)) :
    A ∈ nonZeroDivisors (Matrix (Fin 2) (Fin 2) (R_190 prm)) ↔ ((augQ_190 prm).mapMatrix A).det ≠ 0 := by
  constructor
  · classical
    intro h hdet
    -- a nonzero row `v̄` with `v̄ Ā = 0`, lifted to scalars of `R_190`
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    let w : Fin 2 → (R_190 prm) := fun i => ιR_190 prm (v i)
    have hu : ∀ j, augQ_190 prm ((w ᵥ* A) j) = 0 := fun j => by
      have := congrFun hv j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply] at this
      rw [Matrix.vecMul, dotProduct, map_sum]
      simp only [map_mul, w, augQ_190_ιR]
      exact this
    obtain ⟨y, hy0, hy⟩ := R_190.exists_left_annihilator {(w ᵥ* A) 0, (w ᵥ* A) 1} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact hu _)
    let W : Matrix (Fin 2) (Fin 2) (R_190 prm) := Matrix.of fun i j => if i = 0 then y * w j else 0
    have hWA : W * A = 0 := by
      refine Matrix.ext fun i j => ?_
      simp only [W, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      split_ifs
      · have h1 := hy ((w ᵥ* A) j) (by fin_cases j <;> simp)
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum] at h1
        simpa [mul_assoc] using h1
      · simp
    have hW : W ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
      intro h0
      have := congrFun (congrFun h0 0) i
      simp only [W, Matrix.of_apply, Matrix.zero_apply] at this
      have hu : IsUnit (w i) := isUnit_of_augQ_ne_zero_190
        (show augQ_190 prm (ιR_190 prm (v i)) ≠ 0 by rw [augQ_190_ιR]; exact hi)
      exact hy0 ((hu.mul_left_eq_zero).mp (by simpa using this))
    exact hW ((_root_.mem_nonZeroDivisors_iff.mp h).2 W hWA)
  · intro hdet
    have hu : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det_map_of_ker_le_jacobson (augQ_190 prm) (augQ_190_surjective prm)
        (fun M hM => (R_191_mem_jacobson_iff M).mpr fun i j => by
          simpa using congrFun (congrFun hM i) j)]
      exact isUnit_iff_ne_zero.mpr hdet
    exact hu.mem_nonZeroDivisors

/-- Over a field, a vector `M *ᵥ Pi.single j c` vanishes iff `c = 0` or the column does. -/
theorem eq_zero_of_mulVec_single {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K} {j : Fin 2}
    (hj : M *ᵥ Pi.single j 1 ≠ 0) {c : K} (h : M *ᵥ Pi.single j c = 0) : c = 0 := by
  rw [mulVec_single_one] at hj
  rw [mulVec_single, smul_eq_zero] at h
  rcases h with h | h
  · exact MulOpposite.op_eq_zero_iff _ |>.mp h
  · exact absurd h hj

/-- **Idempotents of `M₂(R_190)`**: `0`, `1`, and the conjugates of `E₀₀`.  Over the local ring
`R_190` (with nil `M₂(J)`) a rank-one idempotent `e` is conjugated to `E₀₀` by the matrix whose
columns are a column of `e` and a column of `1 - e` with nonzero reductions. -/
theorem isIdempotentElem_iff (e : Matrix (Fin 2) (Fin 2) (R_190 prm)) :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 ∨
      ∃ P : (Matrix (Fin 2) (Fin 2) (R_190 prm))ˣ, e = (P : Matrix (Fin 2) (Fin 2) (R_190 prm)) *
        Matrix.single 0 0 (1 : (R_190 prm)) * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) (R_190 prm)) := by
  constructor
  · intro he
    set f : Matrix (Fin 2) (Fin 2) (R_190 prm) →+* Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
      (augQ_190 prm).mapMatrix with hf
    have hnil : ∀ M, f M = 0 → IsNilpotent M := fun M hM =>
      isNilpotent_matrix_of_augQ_eq_zero_190 M fun i j => by
        simpa [f] using congrFun (congrFun hM i) j
    by_cases h0 : f e = 0
    · exact Or.inl (he.eq_zero_of_isNilpotent (hnil e h0))
    by_cases h1 : f e = 1
    · refine Or.inr (Or.inl ?_)
      have := he.one_sub.eq_zero_of_isNilpotent (hnil _ (by rw [map_sub, map_one, h1, sub_self]))
      exact (sub_eq_zero.mp this).symm
    refine Or.inr (Or.inr ?_)
    set E := f e with hE
    have hEE : E * E = E := by rw [hE, ← map_mul, he.eq]
    obtain ⟨j, hj⟩ : ∃ j, E *ᵥ Pi.single j 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (Matrix.ext fun i j => by simpa [mulVec_single_one] using congrFun (hc j) i)
    obtain ⟨k, hk⟩ : ∃ k, (1 - E) *ᵥ Pi.single k 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      refine h1 (sub_eq_zero.mp ?_).symm
      exact Matrix.ext fun i j => by simpa [mulVec_single_one] using congrFun (hc j) i
    set S : Matrix (Fin 2) (Fin 2) (R_190 prm) := Matrix.single j 0 1
    set T : Matrix (Fin 2) (Fin 2) (R_190 prm) := Matrix.single k 1 1
    set P := e * S + (1 - e) * T with hP
    have hfS : f S = Matrix.single j 0 1 := by ext a b; simp [f, S, Matrix.single_apply]
    have hfT : f T = Matrix.single k 1 1 := by ext a b; simp [f, T, Matrix.single_apply]
    have hPu : IsUnit P := by
      have := (R_191_mem_units_iff P).mpr
      refine this fun hdet => ?_
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hfP : P.map (augQ_190 prm) = E * Matrix.single j 0 1 + (1 - E) * Matrix.single k 1 1 := by
        change f P = _
        rw [hP, map_add, map_mul, map_mul, map_sub, map_one, hfS, hfT]
      have h1' : E *ᵥ (P.map (augQ_190 prm) *ᵥ v) = E *ᵥ Pi.single j (v 0) := by
        rw [mulVec_mulVec, hfP, mul_add, ← mul_assoc, ← mul_assoc, hEE, mul_sub, mul_one, hEE,
          sub_self, zero_mul, add_zero, ← mulVec_mulVec, Matrix.single_mulVec, one_mul]
        rfl
      have h2' : (1 - E) *ᵥ (P.map (augQ_190 prm) *ᵥ v) = (1 - E) *ᵥ Pi.single k (v 1) := by
        rw [mulVec_mulVec, hfP, mul_add, ← mul_assoc, ← mul_assoc, sub_mul, one_mul, hEE,
          sub_self, zero_mul, zero_add, sub_mul, one_mul, mul_sub, mul_one, hEE, sub_self,
          sub_zero, ← mulVec_mulVec, Matrix.single_mulVec, one_mul]
        rfl
      rw [hv, mulVec_zero] at h1' h2'
      have hv0' := eq_zero_of_mulVec_single hj h1'.symm
      have hv1' := eq_zero_of_mulVec_single hk h2'.symm
      exact hv0 (funext fun i => by fin_cases i <;> assumption)
    have heP : e * P = P * Matrix.single 0 0 1 := by
      have hS : S * Matrix.single 0 0 1 = S := by
        simp [S, Matrix.single_mul_single_same]
      have hT : T * Matrix.single 0 0 1 = 0 := by
        simp [T, Matrix.single_mul_single_of_ne]
      rw [hP, add_mul, mul_assoc, hS, mul_assoc (1 - e), hT, mul_zero, add_zero, mul_add,
        ← mul_assoc, he.eq, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul, add_zero]
    obtain ⟨U, hU⟩ := hPu
    refine ⟨U, ?_⟩
    rw [hU, ← heP, ← hU, Units.mul_inv_cancel_right]
  · rintro (rfl | rfl | ⟨P, hP⟩)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · rw [hP]
      unfold IsIdempotentElem
      simp only [mul_assoc, Units.inv_mul_cancel_left]
      rw [← mul_assoc (Matrix.single 0 0 1), Matrix.single_mul_single_same, mul_one]

end R_191

/-- **Nilpotents** (`SUB_3`) of `RING_000191 = M₂(R_190)`: the reduction to `M₂(ℚ(t))` has zero
trace and determinant. -/
theorem R_191_mem_nilpotents_iff (x : (R_191 prm)) :
    x ∈ nilpotents (R_191 prm) ↔
      ((x : Matrix (Fin 2) (Fin 2) (R_190 prm)).map (augQ_190 prm)).trace = 0 ∧
        ((x : Matrix (Fin 2) (Fin 2) (R_190 prm)).map (augQ_190 prm)).det = 0 := by
  change IsNilpotent (x : Matrix (Fin 2) (Fin 2) (R_190 prm)) ↔ _
  rw [R_191.isNilpotent_iff]
  exact R_191.isNilpotent_iff_of_field _

/-- `nilpotents (R_191 prm)` as a set (`R_191_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_191_nilpotents_eq :
    (nilpotents (R_191 prm) : Set ((R_191 prm))) =
      {x : (R_191 prm) | ((x : Matrix (Fin 2) (Fin 2) (R_190 prm)).map (augQ_190 prm)).trace = 0 ∧
        ((x : Matrix (Fin 2) (Fin 2) (R_190 prm)).map (augQ_190 prm)).det = 0} :=
  Set.ext fun y => R_191_mem_nilpotents_iff (x := y)

/-- **Idempotents** (`SUB_4`) of `RING_000191 = M₂(R_190)`: `0`, `1` and the conjugates of the
matrix unit `E₀₀`. -/
theorem R_191_mem_idempotents_iff (x : (R_191 prm)) :
    x ∈ idempotents (R_191 prm) ↔ (x : Matrix (Fin 2) (Fin 2) (R_190 prm)) = 0 ∨
      (x : Matrix (Fin 2) (Fin 2) (R_190 prm)) = 1 ∨
      ∃ P : (Matrix (Fin 2) (Fin 2) (R_190 prm))ˣ,
        (x : Matrix (Fin 2) (Fin 2) (R_190 prm)) = (P : Matrix (Fin 2) (Fin 2) (R_190 prm)) *
          Matrix.single 0 0 (1 : (R_190 prm)) * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) (R_190 prm)) :=
  R_191.isIdempotentElem_iff x

/-- `idempotents (R_191 prm)` as a set (`R_191_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_191_idempotents_eq :
    (idempotents (R_191 prm) : Set ((R_191 prm))) =
      {x : (R_191 prm) | (x : Matrix (Fin 2) (Fin 2) (R_190 prm)) = 0 ∨
        (x : Matrix (Fin 2) (Fin 2) (R_190 prm)) = 1 ∨ ∃ P : (Matrix (Fin 2) (Fin 2) (R_190 prm))ˣ,
        (x : Matrix (Fin 2) (Fin 2) (R_190 prm)) = (P : Matrix (Fin 2) (Fin 2) (R_190 prm)) *
        Matrix.single 0 0 (1 : (R_190 prm)) * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) (R_190 prm))} :=
  Set.ext fun y => R_191_mem_idempotents_iff (x := y)

/-- **Zero divisors** (`SUB_9`) of `RING_000191`: exactly the non-units, the matrices whose
reduction to `M₂(ℚ(t))` is singular. -/
theorem R_191_mem_zeroDivisors_iff (x : (R_191 prm)) :
    x ∈ zeroDivisors (R_191 prm) ↔ ((x : Matrix (Fin 2) (Fin 2) (R_190 prm)).map (augQ_190 prm)).det = 0 := by
  change (x : Matrix (Fin 2) (Fin 2) (R_190 prm)) ∉ nonZeroDivisors (Matrix (Fin 2) (Fin 2) (R_190 prm)) ↔ _
  rw [R_191.mem_nonZeroDivisors_iff, not_not]
  rfl

/-- `zeroDivisors (R_191 prm)` as a set (`R_191_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_191_zeroDivisors_eq :
    (zeroDivisors (R_191 prm) : Set ((R_191 prm))) =
      {x : (R_191 prm) | ((x : Matrix (Fin 2) (Fin 2) (R_190 prm)).map (augQ_190 prm)).det = 0} :=
  Set.ext fun y => R_191_mem_zeroDivisors_iff (x := y)


/-! # The singular ideals of `RING_000191 = M₂(R_190)`

`Z(Mₙ(R)) = Mₙ(Z(R))` on each side (`MatrixRows.mem_singularIdeal_iff`,
`MatrixRows.op_mem_singularIdeal_iff`), and `Z(_R R_190) = (a)`, `Z(R_190_R) = (b)`
(`R_190_singularIdeal_eq`, `R_190_mem_singularIdeal_op_iff`). -/

/-- **`SUB_6` (left singular ideal) for `RING_000191`**: `M₂((a))`. -/
theorem R_191_mem_singularIdeal_iff (X : (R_191 prm)) :
    X ∈ singularIdeal (R_191 prm) ↔
      ∀ i j, (X : Matrix (Fin 2) (Fin 2) (R_190 prm)) i j ∈ TwoSidedIdeal.span ({a_R190 prm} : Set (R_190 prm)) := by
  change X ∈ singularIdeal (Matrix (Fin 2) (Fin 2) (R_190 prm)) ↔ _
  rw [MatrixRows.mem_singularIdeal_iff, R_190_singularIdeal_eq]

/-- `singularIdeal (R_191 prm)` as a set (`R_191_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_191_singularIdeal_eq :
    (singularIdeal (R_191 prm) : Set ((R_191 prm))) =
      {X : (R_191 prm) | ∀ i j, (X : Matrix (Fin 2) (Fin 2) (R_190 prm)) i j ∈ TwoSidedIdeal.span
        ({a_R190 prm} : Set (R_190 prm))} :=
  Set.ext fun y => R_191_mem_singularIdeal_iff (X := y)

/-- **`SUB_5` (right singular ideal) for `RING_000191`**: `M₂((b))`. -/
theorem R_191_mem_singularIdeal_op_iff (X : (R_191 prm)ᵐᵒᵖ) :
    X ∈ singularIdeal (R_191 prm)ᵐᵒᵖ ↔
      ∀ i j, (X.unop : Matrix (Fin 2) (Fin 2) (R_190 prm)) i j
        ∈ TwoSidedIdeal.span ({b_R190 prm} : Set (R_190 prm)) := by
  change X ∈ singularIdeal (Matrix (Fin 2) (Fin 2) (R_190 prm))ᵐᵒᵖ ↔ _
  rw [MatrixRows.op_mem_singularIdeal_iff]
  exact forall₂_congr fun i j => R_190_mem_singularIdeal_op_iff _

/-- `singularIdeal (R_191 prm)ᵐᵒᵖ` as a set (`R_191_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_191_singularIdeal_op_eq :
    (singularIdeal (R_191 prm)ᵐᵒᵖ : Set ((R_191 prm)ᵐᵒᵖ)) =
      {X : (R_191 prm)ᵐᵒᵖ | ∀ i j, (X.unop : Matrix (Fin 2) (Fin 2) (R_190 prm)) i j ∈
        TwoSidedIdeal.span ({b_R190 prm} : Set (R_190 prm))} :=
  Set.ext fun y => R_191_mem_singularIdeal_op_iff (X := y)

end DartLean
