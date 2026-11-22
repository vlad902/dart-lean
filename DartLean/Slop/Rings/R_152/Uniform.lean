module

public import DartLean.Slop.Rings.R_152.Def
public import DartLean.Slop.Triangular.TriangularSocle
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

open Matrix

namespace DartLean

/-! # `DIM_000006` for `RING_000152`

`R_152 = M₂(ℝ) × M₂(ℝ)` (DART's own identification of `Cℓ_{2,1}(ℝ)`; the Clifford presentation
is not used).  Write `Eⱼ = single j j 1` for the diagonal matrix units.  Then

  `1 = (E₀,0) + (E₁,0) + (0,E₀) + (0,E₁)`

is a decomposition into four orthogonal idempotents whose left ideals are *column ideals*, and a
column ideal of a matrix ring over a field is a minimal left ideal: if `x = A·Eⱼ ≠ 0` then some
`A i₀ j ≠ 0` and `single j i₀ (A i₀ j)⁻¹ · x = Eⱼ`.  Minimal ⟹ uniform, so
`DartLean/Slop/ChainConditions/OrthogonalIdempotentUniform.lean` gives `udim = 4`, matching DART.
-/

/-- The diagonal matrix unit `Eⱼ ∈ M₂(ℝ)`. -/
noncomputable def R_152_E (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single j j 1

theorem R_152_E_idem (j : Fin 2) : R_152_E j * R_152_E j = R_152_E j := by
  simp [R_152_E]

theorem R_152_E_orthogonal {i j : Fin 2} (h : i ≠ j) : R_152_E i * R_152_E j = 0 := by
  ext a b
  simp only [R_152_E, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = i
  · subst hk; simp [Ne.symm h]
  · rw [ite_eq_right (fun hcon => absurd hcon.2.symm hk), zero_mul]

theorem R_152_E_sum : R_152_E 0 + R_152_E 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [R_152_E, Matrix.single]

/-- **A nonzero element of the column ideal `M₂(ℝ)·Eⱼ` generates `Eⱼ` back.** -/
theorem R_152_exists_mul_eq (j : Fin 2) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X * R_152_E j = X) (hX0 : X ≠ 0) :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ, C * X = R_152_E j := by
  have hne : ∃ i, X i j ≠ 0 := by
    by_contra hcon
    have hc : ∀ i, X i j = 0 := fun i => not_not.mp fun h => hcon ⟨i, h⟩
    refine hX0 ?_
    rw [← hX]
    ext a b
    by_cases hb : b = j
    · subst hb; simpa [R_152_E] using hc a
    · simp [R_152_E, hb]
  obtain ⟨i₀, hi₀⟩ := hne
  refine ⟨Matrix.single j i₀ (X i₀ j)⁻¹, ?_⟩
  calc Matrix.single j i₀ (X i₀ j)⁻¹ * X
      = Matrix.single j i₀ (X i₀ j)⁻¹ * (X * R_152_E j) := by rw [hX]
    _ = Matrix.single j i₀ (X i₀ j)⁻¹ * X * Matrix.single j j 1 := by
          rw [R_152_E, mul_assoc]
    _ = Matrix.single j j ((X i₀ j)⁻¹ * X i₀ j * 1) := Matrix.single_mul_mul_single _ _ _ _ _ _ _
    _ = R_152_E j := by rw [mul_one, inv_mul_cancel₀ hi₀]; rfl

/-! ### The four column ideals of `R_152` -/

/-- `Eⱼ` in the first factor: `(Eⱼ, 0) ∈ R_152`. -/
noncomputable def R_152_uL (j : Fin 2) : R_152 := (R_152_E j, 0)

/-- `Eⱼ` in the second factor: `(0, Eⱼ) ∈ R_152`. -/
noncomputable def R_152_uR (j : Fin 2) : R_152 := (0, R_152_E j)

@[simp] theorem R_152_add_fst (x y : R_152) : (x + y).1 = x.1 + y.1 := rfl

@[simp] theorem R_152_add_snd (x y : R_152) : (x + y).2 = x.2 + y.2 := rfl

@[simp] theorem R_152_one_fst : (1 : R_152).1 = 1 := rfl

@[simp] theorem R_152_one_snd : (1 : R_152).2 = 1 := rfl

@[simp] theorem R_152_mul_fst (x y : R_152) : (x * y).1 = x.1 * y.1 := rfl

@[simp] theorem R_152_mul_snd (x y : R_152) : (x * y).2 = x.2 * y.2 := rfl

theorem R_152_E_ne_zero (j : Fin 2) : R_152_E j ≠ 0 := by
  intro hc
  have : (R_152_E j) j j = 0 := by rw [hc]; rfl
  simp [R_152_E, Matrix.single] at this

theorem R_152_uL_idem (j : Fin 2) : IsIdempotentElem (R_152_uL j) := by
  unfold IsIdempotentElem R_152_uL
  refine Prod.ext ?_ ?_
  · simpa using R_152_E_idem j
  · simp

theorem R_152_uR_idem (j : Fin 2) : IsIdempotentElem (R_152_uR j) := by
  unfold IsIdempotentElem R_152_uR
  refine Prod.ext ?_ ?_
  · simp
  · simpa using R_152_E_idem j

/-- `M₂(ℝ)·Eⱼ ⊕ 0` is a minimal left ideal of `R_152`. -/
theorem R_152_isAtom_uL (j : Fin 2) : IsAtom (Ideal.span ({R_152_uL j} : Set R_152)) := by
  refine isAtom_span_singleton (fun hc => R_152_E_ne_zero j (congrArg Prod.fst hc)) ?_
  intro y hy hy0
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self (R_152_uL_idem j)] at hy
  have hy1 : y.1 * R_152_E j = y.1 := by simpa [R_152_uL] using congrArg Prod.fst hy
  have hy2 : (y.2 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    have := congrArg Prod.snd hy
    simpa [R_152_uL] using this.symm
  have hy10 : y.1 ≠ 0 := fun hc => hy0 (Prod.ext hc hy2)
  obtain ⟨C, hC⟩ := R_152_exists_mul_eq j hy1 hy10
  refine Ideal.mem_span_singleton'.mpr ⟨((C, 0) : R_152), ?_⟩
  refine Prod.ext ?_ ?_
  · simpa [R_152_uL] using hC
  · simp [R_152_uL]

/-- `0 ⊕ M₂(ℝ)·Eⱼ` is a minimal left ideal of `R_152`. -/
theorem R_152_isAtom_uR (j : Fin 2) : IsAtom (Ideal.span ({R_152_uR j} : Set R_152)) := by
  refine isAtom_span_singleton (fun hc => R_152_E_ne_zero j (congrArg Prod.snd hc)) ?_
  intro y hy hy0
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self (R_152_uR_idem j)] at hy
  have hy2 : y.2 * R_152_E j = y.2 := by simpa [R_152_uR] using congrArg Prod.snd hy
  have hy1 : (y.1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    have := congrArg Prod.fst hy
    simpa [R_152_uR] using this.symm
  have hy20 : y.2 ≠ 0 := fun hc => hy0 (Prod.ext hy1 hc)
  obtain ⟨C, hC⟩ := R_152_exists_mul_eq j hy2 hy20
  refine Ideal.mem_span_singleton'.mpr ⟨((0, C) : R_152), ?_⟩
  refine Prod.ext ?_ ?_
  · simp [R_152_uR]
  · simpa [R_152_uR] using hC

/-! ### Assembling `udim R_152 R_152 = 4` -/

theorem R_152_uR_orthogonal : R_152_uR 0 * R_152_uR 1 = 0 ∧ R_152_uR 1 * R_152_uR 0 = 0 := by
  constructor <;>
    (refine Prod.ext ?_ ?_ <;>
      simp [R_152_uR, R_152_E_orthogonal (show (0 : Fin 2) ≠ 1 by decide),
        R_152_E_orthogonal (show (1 : Fin 2) ≠ 0 by decide)])

/-- The partial sum `(0,1) = (0,E₀) + (0,E₁)`. -/
noncomputable def R_152_s2 : R_152 := (0, 1)

/-- The partial sum `(E₁,1) = (E₁,0) + (0,1)`. -/
noncomputable def R_152_s3 : R_152 := (R_152_E 1, 1)

theorem R_152_uR_sum : R_152_uR 0 + R_152_uR 1 = R_152_s2 := by
  refine Prod.ext ?_ ?_
  · simp [R_152_uR, R_152_s2]
  · simpa [R_152_uR, R_152_s2] using R_152_E_sum

theorem R_152_sndOne_idem : IsIdempotentElem R_152_s2 := by
  unfold IsIdempotentElem R_152_s2
  refine Prod.ext ?_ ?_ <;> simp

theorem R_152_uL_one_sum : R_152_uL 1 + R_152_s2 = R_152_s3 := by
  refine Prod.ext ?_ ?_ <;> simp [R_152_uL, R_152_s2, R_152_s3]

theorem R_152_mid_idem : IsIdempotentElem R_152_s3 := by
  unfold IsIdempotentElem R_152_s3
  refine Prod.ext ?_ ?_
  · simpa using R_152_E_idem 1
  · simp

theorem R_152_uL_zero_sum : R_152_uL 0 + R_152_s3 = (1 : R_152) := by
  refine Prod.ext ?_ ?_
  · simpa [R_152_uL, R_152_s3] using R_152_E_sum
  · simp [R_152_uL, R_152_s3]

/-! ### The right-hand value: the four *row* ideals

`DIM_000006` is not symmetric in general, so DART's right-hand value `4` is a separate statement:
`udim R_152ᵐᵒᵖ R_152ᵐᵒᵖ = 4`.  The argument is the mirror image — the minimal *right* ideals are
the row ideals `Eⱼ·M₂(ℝ)` — and it runs through the same `DartLean/Slop/ChainConditions/OrthogonalIdempotentUniform.lean`
machinery applied inside `R_152ᵐᵒᵖ`.
-/

/-- **A nonzero element of the row ideal `Eⱼ·M₂(ℝ)` generates `Eⱼ` back on the right.** -/
theorem R_152_exists_mul_eq' (j : Fin 2) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : R_152_E j * X = X) (hX0 : X ≠ 0) :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ, X * C = R_152_E j := by
  have hne : ∃ b, X j b ≠ 0 := by
    by_contra hcon
    have hc : ∀ b, X j b = 0 := fun b => not_not.mp fun h => hcon ⟨b, h⟩
    refine hX0 ?_
    rw [← hX]
    ext a b
    by_cases ha : a = j
    · subst ha; simpa [R_152_E] using hc b
    · simp [R_152_E, ha]
  obtain ⟨j₀, hj₀⟩ := hne
  refine ⟨Matrix.single j₀ j (X j j₀)⁻¹, ?_⟩
  calc X * Matrix.single j₀ j (X j j₀)⁻¹
      = R_152_E j * X * Matrix.single j₀ j (X j j₀)⁻¹ := by rw [hX]
    _ = Matrix.single j j (1 * X j j₀ * (X j j₀)⁻¹) := by
          rw [R_152_E]; exact Matrix.single_mul_mul_single _ _ _ _ _ _ _
    _ = R_152_E j := by rw [one_mul, mul_inv_cancel₀ hj₀]; rfl

theorem R_152_op_idem {u : R_152} (hu : IsIdempotentElem u) :
    IsIdempotentElem (MulOpposite.op u) := by
  unfold IsIdempotentElem
  rw [← MulOpposite.op_mul, hu.eq]

theorem R_152_mem_op_span {u : R_152} (hu : IsIdempotentElem u) {y : R_152ᵐᵒᵖ}
    (hy : y ∈ Ideal.span ({MulOpposite.op u} : Set R_152ᵐᵒᵖ)) : u * y.unop = y.unop := by
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self (R_152_op_idem hu)] at hy
  have := congrArg MulOpposite.unop hy
  simpa using this

/-- `0 ⊕ Eⱼ·M₂(ℝ)` is a minimal right ideal of `R_152`. -/
theorem R_152_op_isAtom_uL (j : Fin 2) :
    IsAtom (Ideal.span ({MulOpposite.op (R_152_uL j)} : Set R_152ᵐᵒᵖ)) := by
  refine isAtom_span_singleton (fun hc => R_152_E_ne_zero j
    (congrArg Prod.fst (MulOpposite.op_injective (a₁ := R_152_uL j) (a₂ := 0) hc))) ?_
  intro y hy hy0
  have hu := R_152_mem_op_span (R_152_uL_idem j) hy
  have hy1 : R_152_E j * y.unop.1 = y.unop.1 := by simpa [R_152_uL] using congrArg Prod.fst hu
  have hy2 : y.unop.2 = 0 := by simpa [R_152_uL] using (congrArg Prod.snd hu).symm
  have hy10 : y.unop.1 ≠ 0 := by
    intro hc
    exact hy0 (MulOpposite.unop_injective (Prod.ext hc hy2))
  obtain ⟨C, hC⟩ := R_152_exists_mul_eq' j hy1 hy10
  refine Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op ((C, 0) : R_152), ?_⟩
  refine MulOpposite.unop_injective ?_
  refine Prod.ext ?_ ?_
  · simpa [R_152_uL] using hC
  · simp [R_152_uL, hy2]

/-- `Eⱼ·M₂(ℝ) ⊕ 0` is a minimal right ideal of `R_152`. -/
theorem R_152_op_isAtom_uR (j : Fin 2) :
    IsAtom (Ideal.span ({MulOpposite.op (R_152_uR j)} : Set R_152ᵐᵒᵖ)) := by
  refine isAtom_span_singleton (fun hc => R_152_E_ne_zero j
    (congrArg Prod.snd (MulOpposite.op_injective (a₁ := R_152_uR j) (a₂ := 0) hc))) ?_
  intro y hy hy0
  have hu := R_152_mem_op_span (R_152_uR_idem j) hy
  have hy2 : R_152_E j * y.unop.2 = y.unop.2 := by simpa [R_152_uR] using congrArg Prod.snd hu
  have hy1 : y.unop.1 = 0 := by simpa [R_152_uR] using (congrArg Prod.fst hu).symm
  have hy20 : y.unop.2 ≠ 0 := by
    intro hc
    exact hy0 (MulOpposite.unop_injective (Prod.ext hy1 hc))
  obtain ⟨C, hC⟩ := R_152_exists_mul_eq' j hy2 hy20
  refine Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op ((0, C) : R_152), ?_⟩
  refine MulOpposite.unop_injective ?_
  refine Prod.ext ?_ ?_
  · simp [R_152_uR, hy1]
  · simpa [R_152_uR] using hC

end DartLean
