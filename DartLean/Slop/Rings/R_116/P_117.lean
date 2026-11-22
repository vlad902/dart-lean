module

public import DartLean.Slop.Polynomial.MvPolynomialSpanX
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.Rings.R_116.Def
public import MathlibPRs.PR26957.RingTheory.CohenMacaulay.Unmixed

@[expose] public section

open MvPolynomial RingTheory.Sequence

namespace DartLean

/-! # `ℚ[x, y, z]/(xz, yz)` is not Cohen-Macaulay

The failure is the classical one: `R_116` is a plane (`z = 0`) glued to a line (`x = y = 0`) at
the origin, so it is not equidimensional, and cutting by one nonzerodivisor produces an embedded
prime at the origin.

Concretely, `u = x̄ + z̄` is a nonzerodivisor (it is `x` on the plane and `z` on the line, both
nonzero in the domain `ℚ[x, y, z]`), so `Ideal.span {u}` has height `1 = ` the length of the
regular sequence `[u]`.  If `R_116` were Cohen-Macaulay, the unmixedness theorem
(`isCohenMacaulayRing_iff_unmixed`) would force every associated prime of `R_116 ⧸ (u)` to be a
*minimal* prime over `(u)`.  But the origin `𝔫 = (x̄, ȳ, z̄)` **is** associated: modulo `u` one has
`x̄² = u·x̄`, `ȳx̄ = u·ȳ` and `z̄x̄ = 0`, so `𝔫` annihilates the nonzero class of `x̄`, and since `𝔫`
is maximal it *is* that annihilator.  And `𝔫` is not minimal over `(u)`: the prime
`𝔮 = ker(x, z ↦ 0)` satisfies `u ∈ 𝔮 ⊊ 𝔫`.  (Geometrically `𝔮` is the `y`-axis, the component of
`V(u)` through the origin that is one dimension up from the origin itself.) -/

/-! ### A third substitution: the `y`-axis -/

/-- "Set `x := z := 0`", cutting out the `y`-axis. -/
noncomputable def ρ_116 : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.aeval ![0, X 1, 0]

theorem I_116_le_ker_ρ : I_116 ≤ RingHom.ker ρ_116.toRingHom := by
  rw [I_116, Ideal.span_le]
  rintro f (rfl | rfl) <;> simp [RingHom.mem_ker, ρ_116]

/-- `R_116 → ℚ[x, y, z]`: the `y`-axis component. -/
noncomputable def toYAxis_116 : R_116 →+* MvPolynomial (Fin 3) ℚ :=
  Ideal.Quotient.lift I_116 ρ_116.toRingHom fun _ ha ↦ I_116_le_ker_ρ ha

@[simp]
theorem toYAxis_116_π (f : MvPolynomial (Fin 3) ℚ) : toYAxis_116 (π_116 f) = ρ_116 f := rfl

theorem eval_zero_ρ_116 (f : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.eval 0 (ρ_116 f) = MvPolynomial.eval 0 f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ρ_116]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
      have h : MvPolynomial.eval (0 : Fin 3 → ℚ) (X i) = 0 := by simp
      rw [map_mul, map_mul, map_mul, hp, h, mul_zero]
      fin_cases i <;> simp [ρ_116]

/-! ### The two primes at issue -/

/-- The origin `𝔫 = (x̄, ȳ, z̄) ⊆ R_116`, as the kernel of evaluation at the origin. -/
noncomputable def m_116 : Ideal R_116 := RingHom.ker ev0_116

/-- The `y`-axis prime `𝔮 = (x̄, z̄) ⊆ R_116`. -/
noncomputable def q_116 : Ideal R_116 := RingHom.ker toYAxis_116

theorem ev0_116_surjective : Function.Surjective ev0_116 :=
  fun a ↦ ⟨π_116 (C a), by simp⟩

instance m_116_isMaximal : m_116.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ev0_116 ev0_116_surjective

instance q_116_isPrime : q_116.IsPrime := isPrime_ker_of_isDomain toYAxis_116

/-- Evaluation at the origin factors through the `y`-axis component. -/
theorem ev0_eq_eval_toYAxis (a : R_116) :
    ev0_116 a = MvPolynomial.eval 0 (toYAxis_116 a) := by
  obtain ⟨f, rfl⟩ := π_116_surjective a
  rw [toYAxis_116_π, eval_zero_ρ_116, ev0_116_π]

theorem q_116_le_m_116 : q_116 ≤ m_116 := by
  intro a ha
  rw [q_116, RingHom.mem_ker] at ha
  rw [m_116, RingHom.mem_ker, ev0_eq_eval_toYAxis, ha, map_zero]


theorem y_116_mem_m_116 : y_116 ∈ m_116 := by
  rw [m_116, RingHom.mem_ker, y_116, ev0_116_π]
  simp

theorem y_116_notMem_q_116 : y_116 ∉ q_116 := by
  rw [q_116, RingHom.mem_ker, y_116, toYAxis_116_π]
  intro h
  rw [ρ_116, aeval_X] at h
  exact MvPolynomial.X_ne_zero (R := ℚ) (1 : Fin 3) (by simp at h)

/-! ### The nonzerodivisor `u = x̄ + z̄` -/

/-- The nonzerodivisor `u = x̄ + z̄ ∈ R_116`. -/
noncomputable def u_116 : R_116 := π_116 (X 0 + X 2)

theorem toPlane_u_116 : toPlane_116 u_116 = X 0 := by
  rw [u_116, toPlane_116_π, σ_116]
  simp

theorem toLine_u_116 : toLine_116 u_116 = X 2 := by
  rw [u_116, toLine_116_π, τ_116]
  simp

theorem σ_116_X_zero : σ_116 (X 0) = X 0 := by simp [σ_116]

theorem τ_116_X_zero : τ_116 (X 0) = 0 := by simp [τ_116]

theorem u_116_mem_q_116 : u_116 ∈ q_116 := by
  rw [q_116, RingHom.mem_ker, u_116, toYAxis_116_π, ρ_116]
  simp

theorem u_116_mem_m_116 : u_116 ∈ m_116 := q_116_le_m_116 u_116_mem_q_116

/-- `u = x̄ + z̄` is a nonzerodivisor: it is `x` on the plane and `z` on the line. -/
theorem u_116_mul_eq_zero {a : R_116} (h : u_116 * a = 0) : a = 0 := by
  refine eq_zero_of_toPlane_toLine ?_ ?_
  · have h1 := congrArg toPlane_116 h
    rw [map_mul, toPlane_u_116, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 3))
  · have h2 := congrArg toLine_116 h
    rw [map_mul, toLine_u_116, map_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (MvPolynomial.X_ne_zero (R := ℚ) (2 : Fin 3))

theorem u_116_isSMulRegular : IsSMulRegular R_116 u_116 := by
  intro a b hab
  have h : u_116 * (a - b) = 0 := by
    simp only [smul_eq_mul] at hab
    rw [mul_sub, hab, sub_self]
  exact sub_eq_zero.mp (u_116_mul_eq_zero h)

theorem ofList_u_116_ne_top : Ideal.ofList [u_116] ≠ ⊤ := by
  rw [Ideal.ofList_singleton]
  intro h
  refine m_116_isMaximal.ne_top (top_le_iff.mp ?_)
  rw [← h, Ideal.span_le]
  rintro _ rfl
  exact u_116_mem_m_116

theorem ofList_u_116_height : (Ideal.ofList [u_116]).height = ([u_116] : List R_116).length :=
  Ideal.ofList_height_eq_length_of_isWeaklyRegular _
    ((isWeaklyRegular_singleton_iff R_116 u_116).mpr u_116_isSMulRegular) ofList_u_116_ne_top

/-! ### The origin is an associated prime of `R_116 ⧸ (u)` -/

theorem x_116_notMem_span_u : x_116 ∉ Ideal.ofList [u_116] := by
  rw [Ideal.ofList_singleton, Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  obtain ⟨g, rfl⟩ := π_116_surjective c
  have hplane : σ_116 g = 1 := by
    have h1 := congrArg toPlane_116 hc
    rw [map_mul, toPlane_u_116, toPlane_116_π, x_116, toPlane_116_π, σ_116_X_zero] at h1
    have h2 : (X 0 : MvPolynomial (Fin 3) ℚ) * (1 - σ_116 g) = 0 := by
      rw [mul_sub, mul_one, ← h1, sub_self]
    have h3 := (mul_eq_zero.mp h2).resolve_left (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 3))
    exact (sub_eq_zero.mp h3).symm
  have hline : τ_116 g = 0 := by
    have h1 := congrArg toLine_116 hc
    rw [map_mul, toLine_u_116, toLine_116_π, x_116, toLine_116_π, τ_116_X_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (MvPolynomial.X_ne_zero (R := ℚ) (2 : Fin 3))
  have e1 : MvPolynomial.eval (0 : Fin 3 → ℚ) g = 1 := by
    rw [← eval_zero_σ_116, hplane, map_one]
  have e2 : MvPolynomial.eval (0 : Fin 3 → ℚ) g = 0 := by
    rw [← eval_zero_τ_116, hline, map_zero]
  rw [e1] at e2
  exact one_ne_zero e2

theorem m_116_le_span_vars : m_116 ≤ Ideal.span {x_116, y_116, z_116} := by
  intro r hr
  obtain ⟨f, rfl⟩ := π_116_surjective r
  have hf : MvPolynomial.eval (0 : Fin 3 → ℚ) f = 0 := hr
  have hmem := mem_span_X_of_eval_zero hf
  have hsub : Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℚ))
      ≤ Ideal.comap π_116 (Ideal.span {x_116, y_116, z_116}) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    fin_cases i
    · exact Ideal.subset_span (by simp [x_116])
    · exact Ideal.subset_span (by simp [y_116])
    · exact Ideal.subset_span (by simp [z_116])
  exact hsub hmem

theorem x_116_sq : x_116 * x_116 = u_116 * x_116 := by
  rw [x_116, u_116, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, π_116_eq_zero_iff]
  have h : X 0 * X 0 - (X 0 + X 2) * X 0 = -((X 0 : MvPolynomial (Fin 3) ℚ) * X 2) := by ring
  rw [h, I_116]
  exact neg_mem (Ideal.subset_span (by simp))

theorem y_mul_x_116 : y_116 * x_116 = u_116 * y_116 := by
  rw [y_116, x_116, u_116, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, π_116_eq_zero_iff]
  have h : X 1 * X 0 - (X 0 + X 2) * X 1 = -((X 1 : MvPolynomial (Fin 3) ℚ) * X 2) := by ring
  rw [h, I_116]
  exact neg_mem (Ideal.subset_span (by simp))

theorem z_mul_x_116 : z_116 * x_116 = 0 := by
  rw [mul_comm]; exact x_116_mul_z_116

/-- **The origin is an associated prime of `R_116 ⧸ (x̄ + z̄)`**: it is exactly the annihilator of
the class of `x̄`. -/
theorem m_116_mem_associatedPrimes :
    m_116 ∈ associatedPrimes R_116 (R_116 ⧸ Ideal.ofList [u_116]) := by
  set a : R_116 ⧸ Ideal.ofList [u_116] := Ideal.Quotient.mk _ x_116 with ha
  have hane : a ≠ 0 := by
    rw [ha, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact x_116_notMem_span_u
  have hsmul : ∀ r : R_116, r • a = Ideal.Quotient.mk (Ideal.ofList [u_116]) (r * x_116) := by
    intro r; rfl
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  refine ⟨m_116_isMaximal.isPrime, a, ?_⟩
  refine m_116_isMaximal.eq_of_le ?_ ?_
  · intro htop
    have h1 : (1 : R_116) ∈ Submodule.colon ⊥ {a} := htop ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, one_smul, Submodule.mem_bot] at h1
    exact hane h1
  · refine le_trans m_116_le_span_vars ?_
    rw [Ideal.span_le]
    rintro g (rfl | rfl | rfl) <;>
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot, hsmul]
    · rw [x_116_sq, Ideal.Quotient.eq_zero_iff_mem, Ideal.ofList_singleton]
      exact Ideal.mem_span_singleton.mpr ⟨x_116, rfl⟩
    · rw [y_mul_x_116, Ideal.Quotient.eq_zero_iff_mem, Ideal.ofList_singleton]
      exact Ideal.mem_span_singleton.mpr ⟨y_116, rfl⟩
    · rw [z_mul_x_116, map_zero]

/-- **`ℚ[x, y, z]/(xz, yz)` is not Cohen-Macaulay** (`PROP_000117`, `has_on_left = false`).

This is the textbook example of a non-Cohen-Macaulay ring: a plane and a line meeting at a point.
Localized at the origin `𝔪 = (x, y, z)` it has Krull dimension `2` (the plane component) but
depth `1`, because the two irreducible components have different dimensions.  The proof below
runs that failure through the unmixedness theorem: `[x̄ + z̄]` is a regular sequence, so
Cohen-Macaulayness would make every associated prime of `R_116 ⧸ (x̄ + z̄)` minimal over
`(x̄ + z̄)`, whereas the origin is associated (it annihilates the class of `x̄`) and strictly
contains the prime `(x̄, z̄) ∋ x̄ + z̄`. -/
@[dart_ring_property]
theorem not_P_117_R_116 : ¬ P_117 R_116 := by
  dsimp [P_117]
  intro hP
  have hcm : IsCohenMacaulayRing R_116 := hP.choose_spec.2
  have hunmix : (Ideal.ofList [u_116]).IsUnmixed :=
    (isCohenMacaulayRing_iff_unmixed (R := R_116)).mp hcm [u_116] ofList_u_116_height
  have hmin : m_116 ∈ (Ideal.ofList [u_116]).minimalPrimes :=
    (associatedPrimes_eq_minimalPrimes_of_isUnmixed hunmix) ▸ m_116_mem_associatedPrimes
  have hq : Ideal.ofList [u_116] ≤ q_116 := by
    rw [Ideal.ofList_singleton, Ideal.span_le]
    rintro _ rfl
    exact u_116_mem_q_116
  exact y_116_notMem_q_116 (hmin.2 ⟨q_116_isPrime, hq⟩ q_116_le_m_116 y_116_mem_m_116)

end DartLean
