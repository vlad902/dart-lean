module

public import DartLean.Slop.QuasiFrobenius.FrobeniusAlgebra
public import DartLean.Slop.Rings.R_50.Struct

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # A Frobenius form on `RING_000050`

`R_50 = ℝ[x,y,z]/(x², y², xz, yz, z² − xy)` is a five-dimensional local `ℝ`-algebra with basis
`1, x, y, z, xy`, socle `ℝ·xy`, and Frobenius form

`λ(f) = (coefficient of xy in f) + (coefficient of z² in f)`.

The two coefficients must be added because `z² = xy` in `R_50`: that combination is exactly what
makes `λ` vanish on the defining ideal `I_50`.  Nondegeneracy is then read off the multiplication
table, `λ(x·c), λ(y·c), λ(z·c), λ(xy·c), λ(c)` returning the five coordinates of `c`.

Everything is set up so that only *spanning* — the normal form
`c = A·1 + B·x + C·y + D·z + E·xy` — is needed; linear independence of that basis is never used
(and would require exactly the same coefficient functionals).
-/

namespace R_50

/-- The exponent vector of the monomial `x y`. -/
noncomputable def mXY : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
/-- The exponent vector of the monomial `z²`. -/
noncomputable def mZZ : Fin 3 →₀ ℕ := Finsupp.single 2 2

/-- `λ` on `ℝ[x, y, z]`: the coefficient of `xy` plus the coefficient of `z²`. -/
noncomputable def L : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ :=
  MvPolynomial.lcoeff ℝ mXY + MvPolynomial.lcoeff ℝ mZZ

theorem L_apply (f : MvPolynomial (Fin 3) ℝ) : L f = f.coeff mXY + f.coeff mZZ := by
  simp [L]

/-! ### `L` kills `I_50` -/

/-- The ideal of `f` such that `L (a * f) = 0` for **all** `a` — an ideal because
`L (a * (b * f)) = L ((a * b) * f)`. -/
noncomputable def NL : Ideal (MvPolynomial (Fin 3) ℝ) where
  carrier := {f | ∀ a, L (a * f) = 0}
  zero_mem' := by intro a; simp
  add_mem' := by
    intro x y hx hy a
    simp only [Set.mem_ofPred_eq] at hx hy
    rw [mul_add, map_add, hx, hy, add_zero]
  smul_mem' := by
    intro c x hx a
    simp only [Set.mem_ofPred_eq] at hx
    rw [smul_eq_mul, ← mul_assoc]
    exact hx (a * c)

theorem notLe_XX_XY : ¬ (Finsupp.single (0 : Fin 3) 2 ≤ mXY) := fun h => by
  have := h 0
  simp [mXY] at this

theorem notLe_XX_ZZ : ¬ (Finsupp.single (0 : Fin 3) 2 ≤ mZZ) := fun h => by
  have := h 0
  simp [mZZ] at this

theorem notLe_YY_XY : ¬ (Finsupp.single (1 : Fin 3) 2 ≤ mXY) := fun h => by
  have := h 1
  simp [mXY] at this

theorem notLe_YY_ZZ : ¬ (Finsupp.single (1 : Fin 3) 2 ≤ mZZ) := fun h => by
  have := h 1
  simp [mZZ] at this

theorem notLe_XZ_XY :
    ¬ (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 ≤ mXY) := fun h => by
  have := h 2
  simp [mXY] at this

theorem notLe_XZ_ZZ :
    ¬ (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 ≤ mZZ) := fun h => by
  have := h 0
  simp [mZZ] at this

theorem notLe_YZ_XY :
    ¬ (Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 ≤ mXY) := fun h => by
  have := h 2
  simp [mXY] at this

theorem notLe_YZ_ZZ :
    ¬ (Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 ≤ mZZ) := fun h => by
  have := h 1
  simp [mZZ] at this

theorem notLe_ZZ_XY : ¬ (mZZ ≤ mXY) := fun h => by
  have := h 2
  simp [mXY, mZZ] at this

theorem notLe_XY_ZZ : ¬ (mXY ≤ mZZ) := fun h => by
  have := h 0
  simp [mXY, mZZ] at this

/-! ### `L` vanishes on `I_50` -/

theorem L_mul_monomial (a : MvPolynomial (Fin 3) ℝ) (s : Fin 3 →₀ ℕ)
    (h1 : ¬ s ≤ mXY) (h2 : ¬ s ≤ mZZ) : L (a * monomial s 1) = 0 := by
  rw [L_apply, coeff_mul_monomial', coeff_mul_monomial', ite_eq_right h1, ite_eq_right h2, add_zero]

theorem gen1 : (X 0 ^ 2 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 0 2) 1 := by
  rw [X_pow_eq_monomial]

theorem gen2 : (X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 1 2) 1 := by
  rw [X_pow_eq_monomial]

theorem gen3 : (X 0 * X 2 : MvPolynomial (Fin 3) ℝ)
    = monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem gen4 : (X 1 * X 2 : MvPolynomial (Fin 3) ℝ)
    = monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem gen5 : (X 2 ^ 2 - X 0 * X 1 : MvPolynomial (Fin 3) ℝ)
    = monomial mZZ 1 - monomial mXY 1 := by
  rw [X_pow_eq_monomial, X, X, monomial_mul_monomial, one_mul]
  rfl

theorem L_mul_gen5 (a : MvPolynomial (Fin 3) ℝ) :
    L (a * (monomial mZZ 1 - monomial mXY 1)) = 0 := by
  rw [mul_sub, map_sub, L_apply, L_apply, coeff_mul_monomial', coeff_mul_monomial',
    coeff_mul_monomial', coeff_mul_monomial', ite_eq_right notLe_ZZ_XY, ite_eq_left (le_refl mZZ),
    ite_eq_left (le_refl mXY), ite_eq_right notLe_XY_ZZ, tsub_self, tsub_self]
  ring

theorem I_50_le_NL : I_50 ≤ NL := by
  rw [I_50, Ideal.span_le]
  rintro f (rfl | rfl | rfl | rfl | rfl) <;> intro a
  · rw [gen1]; exact L_mul_monomial a _ notLe_XX_XY notLe_XX_ZZ
  · rw [gen2]; exact L_mul_monomial a _ notLe_YY_XY notLe_YY_ZZ
  · rw [gen3]; exact L_mul_monomial a _ notLe_XZ_XY notLe_XZ_ZZ
  · rw [gen4]; exact L_mul_monomial a _ notLe_YZ_XY notLe_YZ_ZZ
  · rw [gen5]; exact L_mul_gen5 a

theorem L_eq_zero_of_mem {f : MvPolynomial (Fin 3) ℝ} (hf : f ∈ I_50) : L f = 0 := by
  have h := I_50_le_NL hf 1
  rwa [one_mul] at h

/-! ### The induced form on `R_50` -/

noncomputable instance : Algebra ℝ R_50 := by unfold R_50; infer_instance

/-- The Frobenius form of `R_50`. -/
noncomputable def lam : R_50 →ₗ[ℝ] ℝ :=
  Submodule.liftQ (Submodule.restrictScalars ℝ I_50) L (fun _f hf => L_eq_zero_of_mem hf)

@[simp] theorem lam_π (f : MvPolynomial (Fin 3) ℝ) : lam (π_50 f) = L f := rfl

/-! ### The multiplication table -/

/-- The image of `z` in `R_50`. -/
noncomputable def zz : R_50 := π_50 (X 2)

theorem yy_yy : yy * yy = 0 := by
  rw [yy, ← map_mul, ← pow_two]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))

theorem xx_zz : xx * zz = 0 := by
  rw [xx, zz, ← map_mul]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))

theorem yy_zz : yy * zz = 0 := by
  rw [yy, zz, ← map_mul]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))

theorem zz_zz : zz * zz = xx * yy := by
  have : zz * zz - xx * yy = 0 := by
    rw [zz, xx, yy, ← map_mul, ← map_mul, ← map_sub]
    refine (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ?_)
    have : X 2 * X 2 - X 0 * X 1 = (X 2 ^ 2 - X 0 * X 1 : MvPolynomial (Fin 3) ℝ) := by ring
    rw [this]
    simp
  exact sub_eq_zero.mp this

theorem xx_xy : xx * (xx * yy) = 0 := by rw [← mul_assoc, DartLean.R_50.xx_sq, zero_mul]
theorem yy_xy : yy * (xx * yy) = 0 := by
  rw [show xx * yy = yy * xx from mul_comm .. , ← mul_assoc, yy_yy, zero_mul]
theorem zz_xy : zz * (xx * yy) = 0 := by
  rw [show zz * (xx * yy) = (xx * zz) * yy from by ring, xx_zz, zero_mul]
theorem xy_xy : (xx * yy) * (xx * yy) = 0 := by
  rw [show (xx * yy) * (xx * yy) = (xx * xx) * (yy * yy) from by ring, DartLean.R_50.xx_sq, zero_mul]

/-! ### Normal form -/

/-- Every element of `R_50` is an `ℝ`-combination of `1, x, y, z, xy`. -/
def NF (u : R_50) : Prop :=
  ∃ A B C D E : ℝ, u = A • 1 + B • xx + C • yy + D • zz + E • (xx * yy)

theorem nf_expand (A B C D E : ℝ) (v : R_50) :
    (A • (1 : R_50) + B • xx + C • yy + D • zz + E • (xx * yy)) * v
      = A • v + B • (xx * v) + C • (yy * v) + D • (zz * v) + E • ((xx * yy) * v) := by
  simp only [add_mul, smul_mul_assoc, one_mul]

theorem NF_add {u v : R_50} (hu : NF u) (hv : NF v) : NF (u + v) := by
  obtain ⟨A, B, C, D, E, rfl⟩ := hu
  obtain ⟨A', B', C', D', E', rfl⟩ := hv
  exact ⟨A + A', B + B', C + C', D + D', E + E', by module⟩

theorem NF_mul_xx {u : R_50} (hu : NF u) : NF (u * xx) := by
  obtain ⟨A, B, C, D, E, rfl⟩ := hu
  refine ⟨0, A, 0, 0, C, ?_⟩
  rw [nf_expand, DartLean.R_50.xx_sq, show yy * xx = xx * yy from mul_comm .., show zz * xx = 0 from by
    rw [mul_comm]; exact xx_zz, show (xx * yy) * xx = 0 from by
    rw [mul_comm]; exact xx_xy]
  module

theorem NF_mul_yy {u : R_50} (hu : NF u) : NF (u * yy) := by
  obtain ⟨A, B, C, D, E, rfl⟩ := hu
  refine ⟨0, 0, A, 0, B, ?_⟩
  rw [nf_expand, yy_yy, show zz * yy = 0 from by rw [mul_comm]; exact yy_zz,
    show (xx * yy) * yy = 0 from by rw [mul_comm]; exact yy_xy]
  module

theorem NF_mul_zz {u : R_50} (hu : NF u) : NF (u * zz) := by
  obtain ⟨A, B, C, D, E, rfl⟩ := hu
  refine ⟨0, 0, 0, A, D, ?_⟩
  rw [nf_expand, xx_zz, yy_zz, zz_zz, show (xx * yy) * zz = 0 from by
    rw [mul_comm]; exact zz_xy]
  module

theorem nf_all (u : R_50) : NF u := by
  obtain ⟨f, rfl⟩ := π_50_surjective u
  induction f using MvPolynomial.induction_on with
  | C a =>
      refine ⟨a, 0, 0, 0, 0, ?_⟩
      rw [show π_50 (C a) = algebraMap ℝ R_50 a from rfl, Algebra.algebraMap_eq_smul_one]
      module
  | add p q hp hq => rw [map_add]; exact NF_add hp hq
  | mul_X p n hp =>
      rw [map_mul]
      fin_cases n
      · exact NF_mul_xx hp
      · exact NF_mul_yy hp
      · exact NF_mul_zz hp

/-! ### Values of `λ` on the spanning set -/

theorem mXY_ne_zero : mXY ≠ 0 := fun h => by
  have := congrArg (fun m : Fin 3 →₀ ℕ => m 0) h
  simp [mXY] at this

theorem mZZ_ne_zero : mZZ ≠ 0 := fun h => by
  have := congrArg (fun m : Fin 3 →₀ ℕ => m 2) h
  simp [mZZ] at this

theorem single_zero_ne_mXY : Finsupp.single (0 : Fin 3) 1 ≠ mXY := fun h => by
  have := congrArg (fun m : Fin 3 →₀ ℕ => m 1) h
  simp [mXY] at this

theorem single_zero_ne_mZZ : Finsupp.single (0 : Fin 3) 1 ≠ mZZ := fun h => by
  have := congrArg (fun m : Fin 3 →₀ ℕ => m 0) h
  simp [mZZ] at this

theorem single_one_ne_mXY : Finsupp.single (1 : Fin 3) 1 ≠ mXY := fun h => by
  have := congrArg (fun m : Fin 3 →₀ ℕ => m 0) h
  simp [mXY] at this

theorem single_one_ne_mZZ : Finsupp.single (1 : Fin 3) 1 ≠ mZZ := fun h => by
  have := congrArg (fun m : Fin 3 →₀ ℕ => m 1) h
  simp [mZZ] at this

theorem single_two_ne_mXY : Finsupp.single (2 : Fin 3) 1 ≠ mXY := fun h => by
  have := congrArg (fun m : Fin 3 →₀ ℕ => m 0) h
  simp [mXY] at this

theorem single_two_ne_mZZ : Finsupp.single (2 : Fin 3) 1 ≠ mZZ := fun h => by
  have := congrArg (fun m : Fin 3 →₀ ℕ => m 2) h
  simp [mZZ] at this

@[simp] theorem lam_one : lam (1 : R_50) = 0 := by
  have h : (1 : R_50) = π_50 1 := (map_one π_50).symm
  rw [h, lam_π, L_apply, coeff_one, coeff_one, ite_eq_right mXY_ne_zero,
    ite_eq_right mZZ_ne_zero, add_zero]

@[simp] theorem lam_xx : lam xx = 0 := by
  rw [xx, lam_π, L_apply, coeff_X, coeff_X, ite_eq_right (Ne.symm single_zero_ne_mXY),
    ite_eq_right (Ne.symm single_zero_ne_mZZ), add_zero]

@[simp] theorem lam_yy : lam yy = 0 := by
  rw [yy, lam_π, L_apply, coeff_X, coeff_X, ite_eq_right (Ne.symm single_one_ne_mXY),
    ite_eq_right (Ne.symm single_one_ne_mZZ), add_zero]

@[simp] theorem lam_zz : lam zz = 0 := by
  rw [zz, lam_π, L_apply, coeff_X, coeff_X, ite_eq_right (Ne.symm single_two_ne_mXY),
    ite_eq_right (Ne.symm single_two_ne_mZZ), add_zero]

@[simp] theorem lam_xy : lam (xx * yy) = 1 := by
  have h : xx * yy = π_50 (monomial mXY 1) := by
    rw [xx, yy, ← map_mul, X, X, monomial_mul_monomial, one_mul]
    rfl
  have hne : mXY ≠ mZZ := fun hc => by
    have := congrArg (fun m : Fin 3 →₀ ℕ => m 0) hc
    simp [mXY, mZZ] at this
  rw [h, lam_π, L_apply, coeff_monomial, coeff_monomial, ite_eq_left rfl,
    ite_eq_right (Ne.symm hne), add_zero]

/-! ### Nondegeneracy -/

theorem expand_xx (A B C D E : ℝ) :
    (A • (1 : R_50) + B • xx + C • yy + D • zz + E • (xx * yy)) * xx
      = A • xx + C • (xx * yy) := by
  rw [nf_expand, DartLean.R_50.xx_sq, show yy * xx = xx * yy from mul_comm .., show zz * xx = 0 from by
    rw [mul_comm]; exact xx_zz, show (xx * yy) * xx = 0 from by rw [mul_comm]; exact xx_xy]
  module

theorem expand_yy (A B C D E : ℝ) :
    (A • (1 : R_50) + B • xx + C • yy + D • zz + E • (xx * yy)) * yy
      = A • yy + B • (xx * yy) := by
  rw [nf_expand, yy_yy, show zz * yy = 0 from by rw [mul_comm]; exact yy_zz,
    show (xx * yy) * yy = 0 from by rw [mul_comm]; exact yy_xy]
  module

theorem expand_zz (A B C D E : ℝ) :
    (A • (1 : R_50) + B • xx + C • yy + D • zz + E • (xx * yy)) * zz
      = A • zz + D • (xx * yy) := by
  rw [nf_expand, xx_zz, yy_zz, zz_zz, show (xx * yy) * zz = 0 from by
    rw [mul_comm]; exact zz_xy]
  module

theorem expand_xy (A B C D E : ℝ) :
    (A • (1 : R_50) + B • xx + C • yy + D • zz + E • (xx * yy)) * (xx * yy)
      = A • (xx * yy) := by
  rw [nf_expand, xx_xy, yy_xy, zz_xy, xy_xy]
  module

theorem lam_nondegenerate (c : R_50) (h : ∀ b : R_50, lam (b * c) = 0) : c = 0 := by
  obtain ⟨A, B, C, D, E, rfl⟩ := nf_all c
  have hE : E = 0 := by
    have h1 := h 1
    rw [one_mul] at h1
    simpa using h1
  have hC : C = 0 := by
    have h2 := h xx
    rw [mul_comm, expand_xx] at h2
    simpa using h2
  have hB : B = 0 := by
    have h3 := h yy
    rw [mul_comm, expand_yy] at h3
    simpa using h3
  have hD : D = 0 := by
    have h4 := h zz
    rw [mul_comm, expand_zz] at h4
    simpa using h4
  have hA : A = 0 := by
    have h5 := h (xx * yy)
    rw [mul_comm, expand_xy] at h5
    simpa using h5
  rw [hA, hB, hC, hD, hE]
  module

/-! ### `R_50` is a finite-dimensional `ℝ`-algebra, hence Frobenius -/

instance : Module.Finite ℝ R_50 := by
  constructor
  refine Submodule.fg_def.mpr ⟨{1, xx, yy, zz, xx * yy}, Set.toFinite _, ?_⟩
  refine Submodule.eq_top_iff'.mpr fun u => ?_
  obtain ⟨A, B, C, D, E, rfl⟩ := nf_all u
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- **`PROP_000019` (quasi-Frobenius) for `RING_000050`.** -/
@[dart_ring_property]
theorem P_19_R_50 : P_19 R_50 :=
  FrobeniusAlgebra.P_19_of_form (k := ℝ) lam lam_nondegenerate

end R_50

end DartLean
