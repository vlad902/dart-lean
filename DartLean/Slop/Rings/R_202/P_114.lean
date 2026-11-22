module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_202.Def
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

@[expose] public section

open MvPolynomial

namespace DartLean

/-! ### `x² + y²` is prime in `ℝ[x, y]` -/

/-- `x² + y² ∈ ℝ[x, y]`, the tangent-cone equation of the sphere at the north pole. -/
noncomputable def sq_202 : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2

/-- The same polynomial read in `(ℝ[y])[x]`: `x² + y²`. -/
noncomputable def gsq_202 : Polynomial (MvPolynomial (Fin 1) ℝ) :=
  Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2)

theorem finSuccEquiv_sq_202 : MvPolynomial.finSuccEquiv ℝ 1 sq_202 = gsq_202 := by
  have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
  rw [sq_202, gsq_202, map_add, map_pow, map_pow, MvPolynomial.finSuccEquiv_X_zero, h1,
    MvPolynomial.finSuccEquiv_X_succ, map_pow]

theorem gsq_202_monic : gsq_202.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)

theorem gsq_202_natDegree : gsq_202.natDegree = 2 := Polynomial.natDegree_X_pow_add_C

theorem gsq_202_coeff_zero : gsq_202.coeff 0 = X 0 ^ 2 := by
  rw [gsq_202, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow]
  norm_num

theorem gsq_202_coeff_one : gsq_202.coeff 1 = 0 := by
  rw [gsq_202, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  norm_num

/-- `x² + y²` is irreducible over `ℝ`: a factorisation into monic linear factors would give
`c² + y² = 0` in `ℝ[y]`, which evaluation at `y = 1` refutes.  (This is where the base field
being *real* enters; over `ℂ` the polynomial factors as `(x + iy)(x − iy)`.) -/
theorem gsq_202_irreducible : Irreducible gsq_202 := by
  by_contra hcon
  rw [gsq_202_monic.not_irreducible_iff_exists_add_mul_eq_coeff gsq_202_natDegree] at hcon
  obtain ⟨c₁, c₂, hmul, hadd⟩ := hcon
  rw [gsq_202_coeff_zero] at hmul
  rw [gsq_202_coeff_one] at hadd
  have hc2 : c₂ = -c₁ := by linear_combination -hadd
  rw [hc2] at hmul
  have hkey : (X 0 : MvPolynomial (Fin 1) ℝ) ^ 2 + c₁ ^ 2 = 0 := by linear_combination hmul
  have h := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℝ))) hkey
  simp only [map_add, map_pow, MvPolynomial.eval_X, map_zero] at h
  nlinarith [sq_nonneg (MvPolynomial.eval (fun _ ↦ (1 : ℝ)) c₁)]

theorem sq_202_prime : Prime sq_202 :=
  (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv ℝ 1).toRingEquiv.toMulEquiv).mp
    (by
      rw [show ((MvPolynomial.finSuccEquiv ℝ 1).toRingEquiv.toMulEquiv sq_202) =
        MvPolynomial.finSuccEquiv ℝ 1 sq_202 from rfl, finSuccEquiv_sq_202]
      exact (UniqueFactorizationMonoid.irreducible_iff_prime).mp gsq_202_irreducible)

/-! ### The prime element `t = 1 − z` of `R_202`

`R_202 ⧸ (1 − z) ≅ ℝ[x, y]/(x² + y²)`: the tangent plane at the north pole cuts the sphere in the
(real) point-pair-free conic `x² + y² = 0`.  That quotient is a domain by `sq_202_prime`, so
`1 − z` is a prime element. -/

/-- "Set `z := 1`": `ℝ[x, y, z] → ℝ[x, y]`. -/
noncomputable def κ_202 : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![X 0, X 1, 1]

/-- The section `ℝ[x, y] → ℝ[x, y, z]`. -/
noncomputable def ι_202 : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval ![X 0, X 1]

@[simp] theorem κ_202_X_zero : κ_202 (X 0) = X 0 := by simp [κ_202]
@[simp] theorem κ_202_X_one : κ_202 (X 1) = X 1 := by simp [κ_202]
@[simp] theorem κ_202_X_two : κ_202 (X 2) = 1 := by simp [κ_202]
@[simp] theorem ι_202_X_zero : ι_202 (X 0) = X 0 := by simp [ι_202]
@[simp] theorem ι_202_X_one : ι_202 (X 1) = X 1 := by simp [ι_202]

theorem ι_202_sq_202 : ι_202 sq_202 = X 0 ^ 2 + X 1 ^ 2 := by
  rw [sq_202, map_add, map_pow, map_pow, ι_202_X_zero, ι_202_X_one]

theorem κ_202_f_202 : κ_202 f_202 = sq_202 := by
  rw [f_202, sq_202, map_sub, map_add, map_add, map_pow, map_pow, map_pow, map_one,
    κ_202_X_zero, κ_202_X_one, κ_202_X_two]
  ring

/-- Every polynomial is congruent to its restriction to `z = 1` modulo `z − 1`. -/
theorem sub_ι_κ_mem (g : MvPolynomial (Fin 3) ℝ) :
    g - ι_202 (κ_202 g) ∈ Ideal.span {(X 2 - 1 : MvPolynomial (Fin 3) ℝ)} := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [κ_202, ι_202]
  | add p q hp hq =>
      have h : p + q - ι_202 (κ_202 (p + q))
          = (p - ι_202 (κ_202 p)) + (q - ι_202 (κ_202 q)) := by
        rw [map_add, map_add]; ring
      rw [h]
      exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
      fin_cases i
      · have h : p * X 0 - ι_202 (κ_202 (p * X 0)) = (p - ι_202 (κ_202 p)) * X 0 := by
          rw [map_mul, map_mul, κ_202_X_zero, ι_202_X_zero]; ring
        rw [show ((⟨0, by norm_num⟩ : Fin 3) : Fin 3) = 0 from rfl, h]
        exact Ideal.mul_mem_right _ _ hp
      · have h : p * X 1 - ι_202 (κ_202 (p * X 1)) = (p - ι_202 (κ_202 p)) * X 1 := by
          rw [map_mul, map_mul, κ_202_X_one, ι_202_X_one]; ring
        rw [show ((⟨1, by norm_num⟩ : Fin 3) : Fin 3) = 1 from rfl, h]
        exact Ideal.mul_mem_right _ _ hp
      · have h : p * X 2 - ι_202 (κ_202 (p * X 2))
            = p * (X 2 - 1) + (p - ι_202 (κ_202 p)) := by
          rw [map_mul, map_mul, κ_202_X_two, map_one]; ring
        rw [show ((⟨2, by norm_num⟩ : Fin 3) : Fin 3) = 2 from rfl, h]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) hp

/-! ### `1 − z` is a prime element of `R_202` -/

instance span_sq_202_isPrime : (Ideal.span {sq_202}).IsPrime :=
  (Ideal.span_singleton_prime sq_202_prime.ne_zero).mpr sq_202_prime

/-- `D_202 = ℝ[x, y]/(x² + y²)`, the coordinate ring of the tangent-plane section of the sphere
at the north pole. -/
@[implicit_reducible]
noncomputable def D_202 := MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {sq_202}

noncomputable instance : CommRing D_202 :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {sq_202}))

instance D_202_isDomain : IsDomain D_202 :=
  inferInstanceAs (IsDomain (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {sq_202}))

/-- `ℝ[x, y, z] → ℝ[x, y]/(x² + y²)`: set `z := 1`. -/
noncomputable def Θ_202 : MvPolynomial (Fin 3) ℝ →+* D_202 :=
  (Ideal.Quotient.mk (Ideal.span {sq_202})).comp κ_202.toRingHom

theorem I_202_le_ker_Θ : I_202 ≤ RingHom.ker Θ_202 := by
  rw [I_202, Ideal.span_le]
  rintro _ rfl
  rw [SetLike.mem_coe, RingHom.mem_ker, Θ_202, RingHom.comp_apply]
  change Ideal.Quotient.mk (Ideal.span {sq_202}) (κ_202 f_202) = 0
  rw [κ_202_f_202, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- `R_202 → ℝ[x, y]/(x² + y²)`, the restriction to the tangent plane `z = 1`. -/
noncomputable def Φ_202 : R_202 →+* D_202 :=
  Ideal.Quotient.lift I_202 Θ_202 fun _ ha ↦ I_202_le_ker_Θ ha

@[simp]
theorem Φ_202_π (g : MvPolynomial (Fin 3) ℝ) : Φ_202 (π_202 g) = Θ_202 g := rfl

/-- `t = 1 − z ∈ R_202`. -/
noncomputable def t_202 : R_202 := π_202 (1 - X 2)

theorem t_202_ne_zero : t_202 ≠ 0 := by
  intro h
  have h2 : (1 - X 2 : MvPolynomial (Fin 3) ℝ) ∈ I_202 := by
    rwa [t_202, show π_202 = Ideal.Quotient.mk I_202 from rfl,
      Ideal.Quotient.eq_zero_iff_mem] at h
  rw [I_202, Ideal.mem_span_singleton] at h2
  obtain ⟨c, hc⟩ := h2
  have h3 := congrArg (MvPolynomial.eval ![(0 : ℝ), 0, -1]) hc
  simp [f_202] at h3

theorem ker_Φ_202 : RingHom.ker Φ_202 = Ideal.span {t_202} := by
  refine le_antisymm (fun a ha ↦ ?_) ?_
  · obtain ⟨g, rfl⟩ := π_202_surjective a
    rw [RingHom.mem_ker, Φ_202_π, Θ_202, RingHom.comp_apply] at ha
    have h1 : κ_202 g ∈ Ideal.span {sq_202} := by
      rwa [show ((Ideal.Quotient.mk (Ideal.span {sq_202})) (κ_202.toRingHom g))
        = Ideal.Quotient.mk (Ideal.span {sq_202}) (κ_202 g) from rfl,
        Ideal.Quotient.eq_zero_iff_mem] at ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (sub_ι_κ_mem g)
    have hι : ι_202 (κ_202 g) = (X 0 ^ 2 + X 1 ^ 2) * ι_202 c := by
      rw [hc, map_mul, ι_202_sq_202]
    have hgc : g - (1 - X 2) * ((1 + X 2) * ι_202 c - d) = f_202 * ι_202 c := by
      rw [f_202]
      linear_combination hd + hι
    rw [Ideal.mem_span_singleton]
    refine ⟨π_202 ((1 + X 2) * ι_202 c - d), ?_⟩
    rw [t_202, ← map_mul, ← sub_eq_zero, ← map_sub, hgc,
      show π_202 = Ideal.Quotient.mk I_202 from rfl, Ideal.Quotient.eq_zero_iff_mem, I_202]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, t_202, Φ_202_π, Θ_202, RingHom.comp_apply]
    change Ideal.Quotient.mk (Ideal.span {sq_202}) (κ_202 (1 - X 2)) = 0
    rw [map_sub, map_one, κ_202_X_two, sub_self, map_zero]

instance span_t_202_isPrime : (Ideal.span {t_202}).IsPrime :=
  ker_Φ_202 ▸ RingHom.ker_isPrime Φ_202

/-- **`1 − z` is a prime element of `R_202`**: the tangent plane at the north pole cuts the sphere
in `x² + y² = 0`, which is irreducible over `ℝ`. -/
theorem t_202_prime : Prime t_202 :=
  (Ideal.span_singleton_prime t_202_ne_zero).mp span_t_202_isPrime

/-! ### The stereographic chart `R_202[1/t] ≅ ℝ[u, v][1/w]`

Stereographic projection from the north pole sends `(x, y, z)` to `(u, v) = (x/t, y/t)` with
`t = 1 − z`, and the sphere relation becomes `t · (u² + v² + 1) = 2`.  Writing
`w = (u² + v² + 1)/2` this reads `t · w = 1`, so inverting `t` on the sphere is the same as
inverting `w` on the plane: `R_202[1/t] ≅ ℝ[u, v][1/w]`.  Since `ℝ[u, v]` is a UFD, so is its
localization, and Nagata's criterion (`UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime`)
transfers factoriality back across the prime element `t`. -/

/-- `w = (u² + v² + 1)/2 ∈ ℝ[u, v]`.  On the sphere `w` is `1/t`. -/
noncomputable def w_202 : MvPolynomial (Fin 2) ℝ := C (1 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2 + 1)

/-- `B_202 = ℝ[u, v][1/w]`, the coordinate ring of the stereographic chart. -/
abbrev B_202 := Localization.Away w_202

/-- `u ∈ B_202`. -/
noncomputable def U_202 : B_202 := algebraMap (MvPolynomial (Fin 2) ℝ) B_202 (X 0)

/-- `v ∈ B_202`. -/
noncomputable def V_202 : B_202 := algebraMap (MvPolynomial (Fin 2) ℝ) B_202 (X 1)

/-- `1/w ∈ B_202`. -/
noncomputable def iw_202 : B_202 := IsLocalization.Away.invSelf (S := B_202) w_202

theorem two_mul_w_202 : (2 : MvPolynomial (Fin 2) ℝ) * w_202 = X 0 ^ 2 + X 1 ^ 2 + 1 := by
  have h2 : (2 : MvPolynomial (Fin 2) ℝ) = C (2 : ℝ) := by simp only [map_ofNat]
  have h : (2 : MvPolynomial (Fin 2) ℝ) * C (1 / 2 : ℝ) = 1 := by
    rw [h2, ← map_mul]
    norm_num
  rw [w_202, ← mul_assoc, h, one_mul]

/-- The defining relation of the chart: `(u² + v² + 1)/w = 2`. -/
theorem key_w_202 : (U_202 ^ 2 + V_202 ^ 2 + 1) * iw_202 = 2 := by
  have h1 : algebraMap (MvPolynomial (Fin 2) ℝ) B_202 (X 0 ^ 2 + X 1 ^ 2 + 1)
      = U_202 ^ 2 + V_202 ^ 2 + 1 := by
    rw [map_add, map_add, map_pow, map_pow, map_one, U_202, V_202]
  rw [← h1, ← two_mul_w_202, map_mul, mul_assoc, iw_202,
    IsLocalization.Away.mul_invSelf, mul_one, map_ofNat]

/-- The chart map `ℝ[x, y, z] → B_202`: `x ↦ u/w`, `y ↦ v/w`, `z ↦ 1 − 1/w`. -/
noncomputable def φ0_202 : MvPolynomial (Fin 3) ℝ →+* B_202 :=
  MvPolynomial.eval₂Hom
    ((algebraMap (MvPolynomial (Fin 2) ℝ) B_202).comp (MvPolynomial.C : ℝ →+* _))
    ![U_202 * iw_202, V_202 * iw_202, 1 - iw_202]

@[simp] theorem φ0_202_X_zero : φ0_202 (X 0) = U_202 * iw_202 := by simp [φ0_202]
@[simp] theorem φ0_202_X_one : φ0_202 (X 1) = V_202 * iw_202 := by simp [φ0_202]
@[simp] theorem φ0_202_X_two : φ0_202 (X 2) = 1 - iw_202 := by simp [φ0_202]

theorem φ0_202_C (r : ℝ) :
    φ0_202 (C r) = algebraMap (MvPolynomial (Fin 2) ℝ) B_202 (C r) := by
  rw [φ0_202, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

theorem φ0_202_f_202 : φ0_202 f_202 = 0 := by
  rw [f_202, map_sub, map_add, map_add, map_pow, map_pow, map_pow, map_one,
    φ0_202_X_zero, φ0_202_X_one, φ0_202_X_two]
  linear_combination iw_202 * key_w_202

theorem I_202_le_ker_φ0 : I_202 ≤ RingHom.ker φ0_202 := by
  rw [I_202, Ideal.span_le]
  rintro _ rfl
  rw [SetLike.mem_coe, RingHom.mem_ker]
  exact φ0_202_f_202

/-- The chart map `R_202 → ℝ[u, v][1/w]`. -/
noncomputable def φ_202 : R_202 →+* B_202 :=
  Ideal.Quotient.lift I_202 φ0_202 fun _ ha ↦ I_202_le_ker_φ0 ha

@[simp]
theorem φ_202_π (g : MvPolynomial (Fin 3) ℝ) : φ_202 (π_202 g) = φ0_202 g := rfl

theorem φ_202_t_202 : φ_202 t_202 = iw_202 := by
  rw [t_202, φ_202_π, map_sub, map_one, φ0_202_X_two]
  ring

/-! ### The inverse chart `ℝ[u, v] → R_202[1/t]` -/

/-- `C_202 = R_202[1/t]`, the sphere minus the north pole. -/
abbrev C_202 := Localization.Away t_202

/-- `1/t ∈ C_202`. -/
noncomputable def it_202 : C_202 := IsLocalization.Away.invSelf (S := C_202) t_202

/-- `x ∈ C_202`. -/
noncomputable def xC_202 : C_202 := algebraMap R_202 C_202 (π_202 (X 0))

/-- `y ∈ C_202`. -/
noncomputable def yC_202 : C_202 := algebraMap R_202 C_202 (π_202 (X 1))

/-- `t ∈ C_202`. -/
noncomputable def tC_202 : C_202 := algebraMap R_202 C_202 t_202

theorem tC_mul_it_202 : tC_202 * it_202 = 1 := IsLocalization.Away.mul_invSelf t_202

theorem tC_202_eq : tC_202 = 1 - algebraMap R_202 C_202 (π_202 (X 2)) := by
  have h : t_202 = 1 - π_202 (X 2) := by rw [t_202, map_sub, map_one]
  have h2 := congrArg (algebraMap R_202 C_202) h
  rw [map_sub, map_one] at h2
  exact h2

/-- The sphere relation in the form used by the chart: `x² + y² = t(2 − t)`. -/
theorem sphere_rel_202 : (π_202 (X 0)) ^ 2 + (π_202 (X 1)) ^ 2 = t_202 * (2 - t_202) := by
  have h2 : (2 : R_202) = π_202 2 := (map_ofNat π_202 2).symm
  rw [t_202, h2, ← map_pow, ← map_pow, ← map_add, ← map_sub, ← map_mul, ← sub_eq_zero, ← map_sub,
    show π_202 = Ideal.Quotient.mk I_202 from rfl, Ideal.Quotient.eq_zero_iff_mem, I_202,
    Ideal.mem_span_singleton]
  exact ⟨1, by rw [f_202]; ring⟩

theorem sphere_rel_C_202 : xC_202 ^ 2 + yC_202 ^ 2 = tC_202 * (2 - tC_202) := by
  have h := congrArg (algebraMap R_202 C_202) sphere_rel_202
  rw [map_add, map_pow, map_pow, map_mul, map_sub, map_ofNat] at h
  exact h

/-- The inverse chart `ℝ[u, v] → R_202[1/t]`: `u ↦ x/t`, `v ↦ y/t`. -/
noncomputable def ψ0_202 : MvPolynomial (Fin 2) ℝ →+* C_202 :=
  MvPolynomial.eval₂Hom
    ((algebraMap R_202 C_202).comp (π_202.comp (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ)))
    ![xC_202 * it_202, yC_202 * it_202]

@[simp] theorem ψ0_202_X_zero : ψ0_202 (X 0) = xC_202 * it_202 := by simp [ψ0_202]
@[simp] theorem ψ0_202_X_one : ψ0_202 (X 1) = yC_202 * it_202 := by simp [ψ0_202]

theorem ψ0_202_C (r : ℝ) : ψ0_202 (C r) = algebraMap R_202 C_202 (π_202 (C r)) := by
  rw [ψ0_202, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply]

/-- `w ↦ 1/t`: this is the defining relation `t · (u² + v² + 1) = 2` of the chart. -/
theorem ψ0_202_w_202 : ψ0_202 w_202 = it_202 := by
  have step1 : (xC_202 * it_202) ^ 2 + (yC_202 * it_202) ^ 2 + 1 = 2 * it_202 := by
    have hre : (xC_202 * it_202) ^ 2 + (yC_202 * it_202) ^ 2 + 1
        = it_202 ^ 2 * (xC_202 ^ 2 + yC_202 ^ 2) + 1 := by ring
    rw [hre, sphere_rel_C_202]
    linear_combination (2 * it_202 - it_202 * tC_202 - 1) * tC_mul_it_202
  have h12 : ψ0_202 (C (1 / 2 : ℝ)) * 2 = 1 := by
    rw [ψ0_202_C, ← map_ofNat (algebraMap R_202 C_202) 2, ← map_mul,
      ← map_ofNat π_202 2, ← map_mul]
    rw [show (C (1 / 2 : ℝ) : MvPolynomial (Fin 3) ℝ) * 2 = 1 by
      rw [← map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ) 2, ← map_mul]
      norm_num]
    rw [map_one, map_one]
  rw [w_202, map_mul, map_add, map_add, map_pow, map_pow, map_one, ψ0_202_X_zero, ψ0_202_X_one,
    step1]
  linear_combination it_202 * h12

theorem isUnit_ψ0_202_w_202 : IsUnit (ψ0_202 w_202) := by
  rw [ψ0_202_w_202]
  exact IsUnit.of_mul_eq_one tC_202 (by rw [mul_comm]; exact tC_mul_it_202)

/-- The inverse chart, extended to the localization: `ℝ[u, v][1/w] → R_202[1/t]`. -/
noncomputable def Ψ_202 : B_202 →+* C_202 :=
  IsLocalization.Away.lift (S := B_202) w_202 isUnit_ψ0_202_w_202

@[simp]
theorem Ψ_202_algebraMap (p : MvPolynomial (Fin 2) ℝ) :
    Ψ_202 (algebraMap (MvPolynomial (Fin 2) ℝ) B_202 p) = ψ0_202 p :=
  IsLocalization.Away.lift_eq _ _ _

theorem Ψ_202_iw_202 : Ψ_202 iw_202 = tC_202 := by
  have h1 : Ψ_202 (algebraMap (MvPolynomial (Fin 2) ℝ) B_202 w_202) * Ψ_202 iw_202 = 1 := by
    rw [← map_mul, iw_202, IsLocalization.Away.mul_invSelf, map_one]
  rw [Ψ_202_algebraMap, ψ0_202_w_202] at h1
  calc Ψ_202 iw_202 = tC_202 * it_202 * Ψ_202 iw_202 := by rw [tC_mul_it_202, one_mul]
    _ = tC_202 * (it_202 * Ψ_202 iw_202) := by ring
    _ = tC_202 := by rw [h1, mul_one]

/-- The two charts are mutually inverse on `ℝ[x, y, z]`. -/
theorem Ψ_comp_φ0_202 : Ψ_202.comp φ0_202 = (algebraMap R_202 C_202).comp π_202 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, φ0_202_C, Ψ_202_algebraMap, ψ0_202_C]
  · intro i
    rw [RingHom.comp_apply, RingHom.comp_apply]
    fin_cases i
    · rw [show ((⟨0, by norm_num⟩ : Fin 3) : Fin 3) = 0 from rfl, φ0_202_X_zero, map_mul,
        U_202, Ψ_202_algebraMap, ψ0_202_X_zero, Ψ_202_iw_202]
      rw [xC_202, mul_assoc, mul_comm it_202 tC_202, tC_mul_it_202, mul_one]
    · rw [show ((⟨1, by norm_num⟩ : Fin 3) : Fin 3) = 1 from rfl, φ0_202_X_one, map_mul,
        V_202, Ψ_202_algebraMap, ψ0_202_X_one, Ψ_202_iw_202]
      rw [yC_202, mul_assoc, mul_comm it_202 tC_202, tC_mul_it_202, mul_one]
    · rw [show ((⟨2, by norm_num⟩ : Fin 3) : Fin 3) = 2 from rfl, φ0_202_X_two, map_sub, map_one,
        Ψ_202_iw_202, tC_202_eq]
      ring

theorem Ψ_φ_202 (a : R_202) : Ψ_202 (φ_202 a) = algebraMap R_202 C_202 a := by
  obtain ⟨g, rfl⟩ := π_202_surjective a
  rw [φ_202_π]
  exact RingHom.congr_fun Ψ_comp_φ0_202 g

theorem φ_202_injective : Function.Injective φ_202 := by
  have hinj : Function.Injective (algebraMap R_202 C_202) :=
    IsLocalization.injective C_202
      (powers_le_nonZeroDivisors_of_noZeroDivisors t_202_ne_zero)
  intro a b hab
  apply hinj
  rw [← Ψ_φ_202 a, ← Ψ_φ_202 b, hab]

/-! ### `R_202[1/t]` *is* the chart, and Nagata's criterion -/

noncomputable instance algebra_R_202_B_202 : Algebra R_202 B_202 := φ_202.toAlgebra

theorem algebraMap_R_202_B_202 : (algebraMap R_202 B_202) = φ_202 := rfl

theorem isUnit_iw_202 : IsUnit iw_202 :=
  IsUnit.of_mul_eq_one (algebraMap (MvPolynomial (Fin 2) ℝ) B_202 w_202)
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf w_202)

/-- `u/w` and `v/w` are the images of `x` and `y`: this is stereographic projection. -/
theorem chart_X_202 (i : Fin 2) :
    algebraMap (MvPolynomial (Fin 2) ℝ) B_202 (X i) * iw_202
      = φ_202 (π_202 (X i.castSucc)) := by
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 2) : Fin 2) = 0 from rfl]
    rw [show ((0 : Fin 2).castSucc) = 0 from rfl, φ_202_π, φ0_202_X_zero, U_202]
  · rw [show ((⟨1, by norm_num⟩ : Fin 2) : Fin 2) = 1 from rfl]
    rw [show ((1 : Fin 2).castSucc) = 1 from rfl, φ_202_π, φ0_202_X_one, V_202]

/-- Every element of `ℝ[u, v]`, cleared of `w`-denominators, comes from the sphere. -/
theorem chart_surj_aux (p : MvPolynomial (Fin 2) ℝ) :
    ∃ (a : R_202) (n : ℕ),
      algebraMap (MvPolynomial (Fin 2) ℝ) B_202 p * iw_202 ^ n = φ_202 a := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨π_202 (C r), 0, by rw [pow_zero, mul_one, φ_202_π, φ0_202_C]⟩
  | add p q hp hq =>
      obtain ⟨a, n, ha⟩ := hp
      obtain ⟨b, m, hb⟩ := hq
      refine ⟨a * t_202 ^ m + b * t_202 ^ n, n + m, ?_⟩
      rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, φ_202_t_202, pow_add]
      linear_combination (iw_202 ^ m) * ha + (iw_202 ^ n) * hb
  | mul_X p i hp =>
      obtain ⟨a, n, ha⟩ := hp
      refine ⟨a * π_202 (X i.castSucc), n + 1, ?_⟩
      rw [map_mul, map_mul, pow_succ]
      linear_combination
        (algebraMap (MvPolynomial (Fin 2) ℝ) B_202 (X i) * iw_202) * ha + (φ_202 a) * chart_X_202 i

/-- **`ℝ[u, v][1/w]` is the localization of the sphere at `t = 1 − z`.** -/
instance isLocalization_away_t_202 : IsLocalization.Away t_202 B_202 := by
  refine (isLocalization_iff (M := Submonoid.powers t_202) (S := B_202)).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    rw [algebraMap_R_202_B_202]
    change IsUnit (φ_202 (t_202 ^ n))
    rw [map_pow, φ_202_t_202]
    exact isUnit_iw_202.pow n
  · intro z
    obtain ⟨⟨p, ⟨m, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (M := Submonoid.powers w_202) z
    obtain ⟨a, n, ha⟩ := chart_surj_aux p
    have hwiw : algebraMap (MvPolynomial (Fin 2) ℝ) B_202 w_202 * iw_202 = 1 :=
      IsLocalization.Away.mul_invSelf w_202
    have hz' : z * (algebraMap (MvPolynomial (Fin 2) ℝ) B_202 w_202) ^ k
        = algebraMap (MvPolynomial (Fin 2) ℝ) B_202 p := by
      rw [← map_pow]; exact hz
    have hzz : z = algebraMap (MvPolynomial (Fin 2) ℝ) B_202 p * iw_202 ^ k := by
      calc z = z * (algebraMap (MvPolynomial (Fin 2) ℝ) B_202 w_202 * iw_202) ^ k := by
              rw [hwiw, one_pow, mul_one]
        _ = z * (algebraMap (MvPolynomial (Fin 2) ℝ) B_202 w_202) ^ k * iw_202 ^ k := by
              rw [mul_pow]; ring
        _ = algebraMap (MvPolynomial (Fin 2) ℝ) B_202 p * iw_202 ^ k := by rw [hz']
    refine ⟨⟨a * t_202 ^ k, ⟨t_202 ^ n, n, rfl⟩⟩, ?_⟩
    rw [algebraMap_R_202_B_202]
    change z * φ_202 (t_202 ^ n) = φ_202 (a * t_202 ^ k)
    rw [map_pow, φ_202_t_202, map_mul, map_pow, φ_202_t_202, hzz]
    linear_combination (iw_202 ^ k) * ha
  · intro x y h
    rw [algebraMap_R_202_B_202] at h
    exact ⟨1, by rw [φ_202_injective h]⟩

/-- **`R_202 = ℝ[x, y, z]/(x² + y² + z² − 1)` is a UFD.**

`t = 1 − z` is a prime element (`t_202_prime`), and inverting it gives the stereographic chart
`ℝ[u, v][1/w]` (`isLocalization_away_t_202`), a localization of a polynomial ring and hence a UFD.
Nagata's criterion then descends factoriality to `R_202` itself. -/
theorem R_202_uniqueFactorizationMonoid : UniqueFactorizationMonoid R_202 :=
  (UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime t_202_prime B_202).mpr
    (UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers w_202) B_202)

/-- **DART records `RING_000202` as a UFD** (`PROP_000114`, `has_on_left = has_on_right = true`).

This is Samuel's theorem that the coordinate ring of the real `n`-sphere is factorial for `n ≥ 2`
(for `n = 1`, DART's `RING_000091`, the class group is `ℤ/2` and the ring is *not* a UFD, exactly
as DART records there).  The proof here is the elementary one: stereographic projection from the
north pole identifies the sphere minus that point with a localization of the affine plane, and
Nagata's criterion carries factoriality back. -/
@[dart_ring_property]
theorem P_114_R_202 : P_114 R_202 := by
  dsimp [P_114, R_202]
  exact ⟨⟨⟨mul_comm⟩⟩, inferInstance, R_202_uniqueFactorizationMonoid⟩

end DartLean
