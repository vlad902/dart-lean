module

public import DartLean.Slop.Rings.R_204.Def
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_169.Subsets
public import DartLean.Slop.Rings.R_169.P_98
public import DartLean.Slop.Matrix.SkewMatrixSubsets
public import DartLean.Slop.Matrix.MatrixTwoConnected
public import DartLean.Slop.Radicals.MatrixJacobson

@[expose] public section

namespace DartLean

/-- **Idempotents** of `M_2`: the matrices acting on the free module of rank 2 as the projection
onto a submodule along a complement. -/
theorem R_204_mem_idempotents_iff (x : R_204) :
    x ∈ idempotents R_204 ↔
      ∃ (p q : Submodule R_169 (Fin 2 → R_169)) (h : IsCompl p q),
        Matrix.toLin' (show Matrix (Fin 2) (Fin 2) R_169 from x) = p.projection q h :=
  matrix_isIdempotentElem_iff_exists_projection (show Matrix (Fin 2) (Fin 2) R_169 from x)

/-- `idempotents R_204` as a set (`R_204_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_204_idempotents_eq :
    (idempotents R_204 : Set R_204) =
      {x : R_204 | ∃ (p q : Submodule R_169 (Fin 2 → R_169)) (h : IsCompl p q), Matrix.toLin'
        (show Matrix (Fin 2) (Fin 2) R_169 from x) = p.projection q h} :=
  Set.ext fun y => R_204_mem_idempotents_iff (x := y)

/-! ### The other subsets of `M₂(R_169)`

Write `N = ℚγ = ker F` for the square-zero minimal ideal of `R_169` (`R_169_jacobson_eq` etc.).
Everything is entrywise in `N` except units (determinant a unit), nilpotents (trace and
determinant in `N`) and zero divisors (determinant with zero constant term). -/

namespace R_204

open R_169

theorem hsq (a b : R_169) (ha : F a = 0) (hb : F b = 0) : a * b = 0 :=
  mul_eq_zero_of_mem_span ((F_eq_zero_iff a).mp ha) ((F_eq_zero_iff b).mp hb)

end R_204

open R_169 R_204

/-- **Jacobson radical** (`SUB_1`) of `RING_000204 = M₂(R_169)`: the matrices with entries in
`ℚγ = J(R_169)`. -/
theorem R_204_mem_jacobson_iff (x : R_204) :
    x ∈ Ring.jacobson R_204 ↔
      ∀ i j, (x : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span ({γ_R169} : Set R_169) := by
  change x ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) R_169) ↔ _
  rw [ring_jacobson_matrix, Ideal.mem_matrix, R_169_jacobson_eq]

/-- `Ring.jacobson R_204` as a set (`R_204_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_204_jacobson_eq :
    (Ring.jacobson R_204 : Set R_204) =
      {x : R_204 | ∀ i j, (x : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span
        ({γ_R169} : Set R_169)} :=
  Set.ext fun y => R_204_mem_jacobson_iff (x := y)

/-- **Units** (`SUB_2`) of `RING_000204`: the determinant is a unit of `R_169`, i.e. `F (det x)`
is a nonzero rational constant. -/
theorem R_204_mem_units_iff (x : R_204) :
    x ∈ units R_204 ↔
      ∃ c : ℚ, c ≠ 0 ∧
        F (Matrix.det (x : Matrix (Fin 2) (Fin 2) R_169)) = MvPolynomial.C c := by
  change IsUnit (x : Matrix (Fin 2) (Fin 2) R_169) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det]
  exact R_169_mem_units_iff _

/-- `units R_204` as a set (`R_204_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_204_units_eq :
    (units R_204 : Set R_204) =
      {x : R_204 | ∃ c : ℚ, c ≠ 0 ∧ F (Matrix.det (x : Matrix (Fin 2) (Fin 2) R_169)) =
        MvPolynomial.C c} :=
  Set.ext fun y => R_204_mem_units_iff (x := y)

namespace R_204

open R_169

theorem isNilpotent_iff (A : Matrix (Fin 2) (Fin 2) R_169) :
    IsNilpotent A ↔ A.trace ∈ Ideal.span ({γ_R169} : Set R_169) ∧
      A.det ∈ Ideal.span ({γ_R169} : Set R_169) := by
  constructor
  · rintro ⟨k, hk⟩
    have hdet : A.det ∈ Ideal.span ({γ_R169} : Set R_169) :=
      mem_span_γ_of_isNilpotent ⟨k, by simp [← Matrix.det_pow, hk]⟩
    refine ⟨?_, hdet⟩
    -- reduce along `F` to the domain `D_169`, where `B² = tr(B) • B`
    set B : Matrix (Fin 2) (Fin 2) D_169 := F.mapMatrix A
    have hdetB : B.det = 0 := by
      rw [← RingHom.map_det, (F_eq_zero_iff _).mpr hdet]
    have htrB : B.trace = F A.trace := by
      simp [B, Matrix.trace_fin_two]
    have hB2 : B * B = B.trace • B := by
      rw [MatrixTwoConn.mul_self_eq B, hdetB, zero_smul, sub_zero]
    have hpow : ∀ m : ℕ, B ^ (m + 1) = B.trace ^ m • B := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, smul_mul_assoc, hB2, smul_smul, ← pow_succ]
    have hBk : B ^ (k + 1) = 0 := by
      rw [pow_succ, show B ^ k = F.mapMatrix (A ^ k) from (map_pow _ _ _).symm, hk, map_zero,
        zero_mul]
    rw [hpow] at hBk
    rw [← F_eq_zero_iff, ← htrB]
    by_contra ht
    have hB0 : B = 0 := by
      refine Matrix.ext fun i j => ?_
      have := congrFun (congrFun hBk i) j
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ ht)
    exact ht (by rw [hB0, Matrix.trace_zero])
  · rintro ⟨ht, hd⟩
    refine ⟨4, ?_⟩
    have hA2 : ∀ i j, (A * A) i j ∈ Ideal.span ({γ_R169} : Set R_169) := by
      intro i j
      rw [MatrixTwoConn.mul_self_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul]
      exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ ht) (Ideal.mul_mem_right _ _ hd)
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_mem_span (hA2 i k) (hA2 k j)

theorem notMem_nonZeroDivisors_iff (A : Matrix (Fin 2) (Fin 2) R_169) :
    A ∉ nonZeroDivisors (Matrix (Fin 2) (Fin 2) R_169) ↔ ε A.det = 0 := by
  constructor
  · intro h
    by_contra hε
    apply h
    have hreg : ∀ r : R_169, A.det * r = 0 → r = 0 := fun r hr =>
      (mul_eq_zero_iff_of_ε_ne_zero hε).mp (by rwa [mul_comm] at hr)
    refine mem_nonZeroDivisors_iff.mpr ⟨fun B hB => ?_, fun B hB => ?_⟩
    · have : A.det • B = 0 := by
        rw [← smul_one_mul, ← Matrix.adjugate_mul, mul_assoc, hB, mul_zero]
      exact Matrix.ext fun i j => hreg _ (by simpa using congrFun (congrFun this i) j)
    · have : A.det • B = 0 := by
        rw [← mul_smul_one, ← Matrix.mul_adjugate, ← mul_assoc, hB, zero_mul]
      exact Matrix.ext fun i j => hreg _ (by simpa using congrFun (congrFun this i) j)
  · intro hε h
    have hdet : (ε.mapMatrix A).det = 0 := by rw [← RingHom.map_det, hε]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let B : Matrix (Fin 2) (Fin 2) R_169 := Matrix.of fun i _ => κ (v i) * γ_R169
    have hAB : A * B = 0 := by
      refine Matrix.ext fun i j => ?_
      have hi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply] at hi
      simp only [B, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      have : ∀ k, A i k * (κ (v k) * γ_R169) = κ (ε (A i k) * v k) * γ_R169 := fun k => by
        rw [← mul_assoc, mul_γ, map_mul, ε_κ, map_mul, mul_assoc]
      simp only [this, ← Finset.sum_mul, ← map_sum, hi, map_zero, zero_mul]
    have hB : B ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
      intro h0
      exact hi (κ_mul_γ_eq_zero (by simpa [B] using congrFun (congrFun h0 i) 0))
    exact hB ((mem_nonZeroDivisors_iff.mp h).1 B hAB)

end R_204

/-- **Nilpotents** (`SUB_3`) of `RING_000204`: trace and determinant lie in `ℚγ`. -/
theorem R_204_mem_nilpotents_iff (x : R_204) :
    x ∈ nilpotents R_204 ↔
      (x : Matrix (Fin 2) (Fin 2) R_169).trace ∈ Ideal.span ({γ_R169} : Set R_169) ∧
      (x : Matrix (Fin 2) (Fin 2) R_169).det ∈ Ideal.span ({γ_R169} : Set R_169) :=
  R_204.isNilpotent_iff x

/-- `nilpotents R_204` as a set (`R_204_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_204_nilpotents_eq :
    (nilpotents R_204 : Set R_204) =
      {x : R_204 | (x : Matrix (Fin 2) (Fin 2) R_169).trace ∈ Ideal.span ({γ_R169} : Set R_169) ∧
        (x : Matrix (Fin 2) (Fin 2) R_169).det ∈ Ideal.span ({γ_R169} : Set R_169)} :=
  Set.ext fun y => R_204_mem_nilpotents_iff (x := y)

/-- **Zero divisors** (`SUB_9`) of `RING_000204`: the determinant has zero constant term, i.e.
is a zero divisor of `R_169`. -/
theorem R_204_mem_zeroDivisors_iff (x : R_204) :
    x ∈ zeroDivisors R_204 ↔ ε (Matrix.det (x : Matrix (Fin 2) (Fin 2) R_169)) = 0 :=
  R_204.notMem_nonZeroDivisors_iff x

/-- `zeroDivisors R_204` as a set (`R_204_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_204_zeroDivisors_eq :
    (zeroDivisors R_204 : Set R_204) =
      {x : R_204 | ε (Matrix.det (x : Matrix (Fin 2) (Fin 2) R_169)) = 0} :=
  Set.ext fun y => R_204_mem_zeroDivisors_iff (x := y)

/-- **Left singular ideal** (`SUB_6`) of `RING_000204`: entrywise in `ℚγ`. -/
theorem R_204_mem_singularIdeal_iff (x : R_204) :
    x ∈ singularIdeal R_204 ↔
      ∀ i j, (x : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span ({γ_R169} : Set R_169) := by
  change x ∈ singularIdeal (Matrix (Fin 2) (Fin 2) R_169) ↔ _
  rw [MatrixRows.mem_singularIdeal_iff]
  simp only [R_169_mem_singularIdeal_iff]

/-- `singularIdeal R_204` as a set (`R_204_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_204_singularIdeal_eq :
    (singularIdeal R_204 : Set R_204) =
      {x : R_204 | ∀ i j, (x : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span
        ({γ_R169} : Set R_169)} :=
  Set.ext fun y => R_204_mem_singularIdeal_iff (x := y)

/-- **Left socle** (`SUB_8`) of `RING_000204`: entrywise in `ℚγ`. -/
theorem R_204_mem_socle_iff (x : R_204) :
    x ∈ Ring.socle R_204 ↔
      ∀ i j, (x : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span ({γ_R169} : Set R_169) := by
  change x ∈ Ring.socle (Matrix (Fin 2) (Fin 2) R_169) ↔ _
  rw [MatrixRows.mem_socle_iff, DartLean.R_169_socle_eq]

/-- `Ring.socle R_204` as a set (`R_204_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_204_socle_eq :
    (Ring.socle R_204 : Set R_204) =
      {x : R_204 | ∀ i j, (x : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span
        ({γ_R169} : Set R_169)} :=
  Set.ext fun y => R_204_mem_socle_iff (x := y)

/-- **Right singular ideal** (`SUB_5`) of `RING_000204`: entrywise in `ℚγ`. -/
theorem R_204_mem_singularIdeal_op_iff (X : R_204ᵐᵒᵖ) :
    X ∈ singularIdeal R_204ᵐᵒᵖ ↔
      ∀ i j,
        (X.unop : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span ({γ_R169} : Set R_169) := by
  change X ∈ singularIdeal (Matrix (Fin 2) (Fin 2) R_169)ᵐᵒᵖ ↔ _
  rw [MatrixRows.op_mem_singularIdeal_iff]
  simp only [op_mem_singularIdeal_op_iff, R_169_mem_singularIdeal_iff]

/-- `singularIdeal R_204ᵐᵒᵖ` as a set (`R_204_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_204_singularIdeal_op_eq :
    (singularIdeal R_204ᵐᵒᵖ : Set R_204ᵐᵒᵖ) =
      {X : R_204ᵐᵒᵖ | ∀ i j, (X.unop : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span
        ({γ_R169} : Set R_169)} :=
  Set.ext fun y => R_204_mem_singularIdeal_op_iff (X := y)

/-- **Right socle** (`SUB_7`) of `RING_000204`: entrywise in `ℚγ`. -/
theorem R_204_mem_socle_op_iff (X : R_204ᵐᵒᵖ) :
    X ∈ Ring.socle R_204ᵐᵒᵖ ↔
      ∀ i j,
        (X.unop : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span ({γ_R169} : Set R_169) := by
  change X ∈ Ring.socle (Matrix (Fin 2) (Fin 2) R_169)ᵐᵒᵖ ↔ _
  rw [MatrixRows.op_mem_socle_iff]
  simp only [op_mem_socle_op_iff, DartLean.R_169_socle_eq]

/-- `Ring.socle R_204ᵐᵒᵖ` as a set (`R_204_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_204_socle_op_eq :
    (Ring.socle R_204ᵐᵒᵖ : Set R_204ᵐᵒᵖ) =
      {X : R_204ᵐᵒᵖ | ∀ i j, (X.unop : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span
        ({γ_R169} : Set R_169)} :=
  Set.ext fun y => R_204_mem_socle_op_iff (X := y)

/-- **Prime radical** (`SUB_11`) of `RING_000204`: entrywise in `ℚγ = ker F`. -/
theorem R_204_mem_primeRadical_iff (x : R_204) :
    x ∈ primeRadical R_204 ↔
      ∀ i j, (x : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span ({γ_R169} : Set R_169) := by
  change x ∈ primeRadical (Matrix (Fin 2) (Fin 2) R_169) ↔ _
  rw [MatrixRows.mem_primeRadical_iff_of_sq_ker F hsq]
  simp only [F_eq_zero_iff]

/-- `primeRadical R_204` as a set (`R_204_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_204_primeRadical_eq :
    (primeRadical R_204 : Set R_204) =
      {x : R_204 | ∀ i j, (x : Matrix (Fin 2) (Fin 2) R_169) i j ∈ Ideal.span
        ({γ_R169} : Set R_169)} :=
  Set.ext fun y => R_204_mem_primeRadical_iff (x := y)

end DartLean
