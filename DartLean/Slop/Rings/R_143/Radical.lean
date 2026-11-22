module

public import DartLean.Slop.Rings.R_143.Def
public import DartLean.Slop.Regular.GoodearlBergmanRegular
public import DartLean.Slop.Triangular.TriangularRing

@[expose] public section

namespace DartLean

variable (prm : R_143.Param)

/-! # The Jacobson radical of `RING_000143`

`R_143 = [[A, A/L], [0, ℚ]] = TrivSqZeroExt (A × ℚ) (A/L)` with `A = R_142` von Neumann regular,
hence semiprimitive.  So `J(R_143) = [[0, A/L], [0, 0]]` is the kernel of the diagonal projection
`R_143 ↠ A × ℚ`, and it squares to zero. -/

namespace R_143

/-- The diagonal projection `[[a, n], [0, q]] ↦ (a, q)`. -/
noncomputable def diagProj : R_143 prm →+* R_142 × ℚ :=
  TrivSqZeroExt.fstRingHom (R_142 × ℚ) (R_143N prm)

@[simp] theorem diagProj_apply (x : R_143 prm) : diagProj prm x = x.fst := rfl

theorem diagProj_surjective : Function.Surjective (diagProj prm) := fun p =>
  ⟨TrivSqZeroExt.inl p, rfl⟩

theorem diagProj_diag (p : R_142 × ℚ) : diagProj prm (R_143.diag prm p) = p := rfl

theorem isVonNeumannRegular_diag : IsVonNeumannRegular (R_142 × ℚ) := by
  intro p
  obtain ⟨y, hy⟩ := R_142.isVonNeumannRegular_R_142 p.1
  refine ⟨(y, p.2⁻¹), Prod.ext hy ?_⟩
  change p.2 = p.2 * p.2⁻¹ * p.2
  by_cases h : p.2 = 0
  · simp [h]
  · rw [mul_inv_cancel₀ h, one_mul]

theorem jacobson_diag_eq_bot : Ring.jacobson (R_142 × ℚ) = ⊥ :=
  jacobson_eq_bot_of_isVonNeumannRegular isVonNeumannRegular_diag

theorem mem_jacobson_iff {x : R_143 prm} : x ∈ Ring.jacobson (R_143 prm) ↔ x.fst = 0 := by
  have := TrivSqZeroExt.mem_jacobson_iff (R := R_142 × ℚ) (M := R_143N prm) (x := x)
  rw [jacobson_diag_eq_bot, Ideal.mem_bot] at this
  exact this

/-- Elements with zero diagonal multiply to zero. -/
theorem mul_eq_zero_of_fst_eq_zero {x y : R_143 prm} (hx : x.fst = 0) (hy : y.fst = 0) :
    x * y = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [R_143.fst_mul prm, hx, zero_mul]; rfl
  · rw [R_143.snd_mul prm, hx, hy, zero_smul, MulOpposite.op_zero, zero_smul, add_zero]; rfl

end R_143

/-- `Ring.jacobson R_143` as a set (`R_143.mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_143_jacobson_eq : (Ring.jacobson (R_143 prm) : Set (R_143 prm))
    = {x : R_143 prm | x.fst = 0} :=
  Set.ext fun _ => R_143.mem_jacobson_iff prm

end DartLean
