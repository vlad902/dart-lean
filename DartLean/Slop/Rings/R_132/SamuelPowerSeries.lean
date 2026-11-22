module

public import DartLean.Slop.Rings.R_132.P_114
public import DartLean.Slop.PowerSeries.SamuelPowerSeries
public import Mathlib.Algebra.DualNumber

@[expose] public section

/-! # `R_132⟦X⟧` is not a UFD (Samuel)

We check the hypotheses of `SamuelPowerSeries.not_uniqueFactorizationMonoid_powerSeries_of_sq_eq`
(Samuel 1961, Thm 4.1 with `(i, j, k) = (2, 3, 7)`) for `a = x`, `b = z`, `c = y` in
`R_132 = 𝔽[x,y,z]_{(x,y,z)}/(x² + y³ + z⁷)`: `x² = (−1)·z⁷ + (−1)·y³`, `z` is prime,
`z ∤ y`, `y` is prime to `z` (`R_132` is a UFD) and `x ∉ (y, z)`.  The last two non-membership
facts use the local homomorphisms `R_132 → 𝔽[ε]`, `x, y, z ↦ pε, qε, rε` (well defined since
`ε² = 0`). -/

open MvPolynomial DualNumber

namespace DartLean.R_132.Samuel

variable (prm : R_132.Param.{u})

/-- `x ↦ pε`, `y ↦ qε`, `z ↦ rε` on `𝔽[x,y,z]`. -/
noncomputable def D₀ (p q r : prm.F) : R_132Poly prm →ₐ[prm.F] DualNumber prm.F :=
  aeval ![TrivSqZeroExt.inl p * ε, TrivSqZeroExt.inl q * ε, TrivSqZeroExt.inl r * ε]

theorem D₀_f (p q r : prm.F) : D₀ prm p q r (f_132 prm) = 0 := by
  have key : ∀ s : prm.F, (TrivSqZeroExt.inl s * ε : DualNumber prm.F) ^ 2 = 0 := fun s => by
    rw [mul_pow, sq ε, eps_mul_eps, mul_zero]
  simp only [D₀, f_132, map_add, map_pow, aeval_X]
  simp [key, pow_eq_zero_of_le (show 2 ≤ 3 by norm_num) (key _),
    pow_eq_zero_of_le (show 2 ≤ 7 by norm_num) (key _)]

end DartLean.R_132.Samuel

namespace DartLean.R_132.Samuel

variable (prm : R_132.Param.{u})

/-- `D₀` on `A_132`. -/
noncomputable def D₁ (p q r : prm.F) : A_132 prm →+* DualNumber prm.F :=
  Ideal.Quotient.lift _ (D₀ prm p q r).toRingHom fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    change D₀ prm p q r (c * f_132 prm) = 0
    rw [map_mul, D₀_f, mul_zero]

theorem D₁_π (p q r : prm.F) (g : R_132Poly prm) : D₁ prm p q r (π_132 prm g) = D₀ prm p q r g :=
  rfl

theorem fst_D₁ (p q r : prm.F) (a : A_132 prm) : (D₁ prm p q r a).fst = ε_132 prm a := by
  obtain ⟨g, rfl⟩ := π_132_surjective prm a
  rw [D₁_π, ε_132_π]
  have : (TrivSqZeroExt.fstHom prm.F prm.F prm.F).toRingHom.comp (D₀ prm p q r).toRingHom =
      eval₂Hom (RingHom.id _) 0 := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [D₀]
    · intro i; fin_cases i <;> simp [D₀]
  exact congrArg (fun φ : R_132Poly prm →+* prm.F => φ g) this

theorem isUnit_D₁ (p q r : prm.F) (a : (m_132 prm).primeCompl) : IsUnit (D₁ prm p q r a) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_D₁, isUnit_iff_ne_zero]
  intro h
  have hk : (a : A_132 prm) ∈ RingHom.ker (ε_132 prm) := RingHom.mem_ker.mpr h
  rw [ker_ε_132] at hk
  exact a.property hk

/-- The local homomorphism `R_132 → 𝔽[ε]`, `x, y, z ↦ pε, qε, rε`. -/
noncomputable def D (p q r : prm.F) : Localization.AtPrime (m_132 prm) →+* DualNumber prm.F :=
  IsLocalization.lift (M := (m_132 prm).primeCompl) (isUnit_D₁ prm p q r)

theorem D_algebraMap (p q r : prm.F) (g : R_132Poly prm) :
    D prm p q r (algebraMap (A_132 prm) _ (π_132 prm g)) = D₀ prm p q r g := by
  rw [D, IsLocalization.lift_eq, D₁_π]

/-- `x, y, z ∈ R_132`. -/
noncomputable def el (i : Fin 3) : Localization.AtPrime (m_132 prm) :=
  algebraMap (A_132 prm) _ (π_132 prm (X i))

theorem D_el (p q r : prm.F) (i : Fin 3) :
    D prm p q r (el prm i) = TrivSqZeroExt.inl (![p, q, r] i) * ε := by
  rw [el, D_algebraMap, D₀, aeval_X]; fin_cases i <;> rfl

theorem eps_ne_zero : (ε : DualNumber prm.F) ≠ 0 := fun h => by
  simpa using congrArg TrivSqZeroExt.snd h

theorem x_not_mem (s t : Localization.AtPrime (m_132 prm)) :
    el prm 0 ≠ el prm 2 * s + el prm 1 * t := fun h => by
  have := congrArg (D prm 1 0 0) h
  simp only [map_add, map_mul, D_el] at this
  exact eps_ne_zero prm (by simpa using this)

theorem z_not_dvd_y : ¬ el prm 2 ∣ el prm 1 := fun h => by
  have := map_dvd (D prm 0 1 0) h
  simp only [D_el] at this
  exact eps_ne_zero prm (by simpa using this)

theorem prime_z : Prime (el prm 2) := by
  have hmem : R_132.P114.zA prm ∈ m_132 prm := Ideal.subset_span (by simp [R_132.P114.zA])
  have hd : Disjoint ((m_132 prm).primeCompl : Set (A_132 prm)) (Ideal.span {R_132.P114.zA prm}) := by
    rw [Set.disjoint_left]
    intro a ha ha'
    exact ha ((Ideal.span_singleton_le_iff_mem _).mpr hmem ha')
  have hP := IsLocalization.isPrime_of_isPrime_disjoint (m_132 prm).primeCompl
    (Localization.AtPrime (m_132 prm)) _ (R_132.P114.span_zA_isPrime prm) hd
  rw [Ideal.map_span, Set.image_singleton] at hP
  have hne : el prm 2 ≠ 0 := by
    rw [el, ← map_zero (algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm)))]
    exact fun h => R_132.P114.zA_ne_zero prm
      (IsLocalization.injective _ (m_132 prm).primeCompl_le_nonZeroDivisors h)
  exact (Ideal.span_singleton_prime hne).mp hP

theorem y_dvd_of_dvd_mul_z (d : Localization.AtPrime (m_132 prm)) (h : el prm 1 ∣ d * el prm 2) :
    el prm 1 ∣ d := by
  have := R_132.P114.A_uniqueFactorizationMonoid prm
  have hufd : UniqueFactorizationMonoid (Localization.AtPrime (m_132 prm)) :=
    UniqueFactorizationMonoid.of_isLocalization (m_132 prm).primeCompl _
  exact (((prime_z prm).irreducible.isRelPrime_iff_not_dvd).mpr (z_not_dvd_y prm)).symm
    |>.dvd_of_dvd_mul_right h

theorem rel : el prm 0 ^ 2 = -1 * el prm 2 ^ 7 + -1 * el prm 1 ^ 3 := by
  have hf : algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm)) (π_132 prm (f_132 prm)) = 0 := by
    rw [(R_132.P114.π_eq_zero_iff prm _).mpr dvd_rfl, map_zero]
  simp only [f_132, map_add, map_pow] at hf
  simp only [el]
  linear_combination hf

/-- **Samuel**: `R_132⟦X⟧` is not a UFD (Samuel 1961, Thm 4.1 with `a = x`, `b = z`, `c = y`). -/
theorem not_uniqueFactorizationMonoid_powerSeries :
    ¬ UniqueFactorizationMonoid (PowerSeries (Localization.AtPrime (m_132 prm))) :=
  SamuelPowerSeries.not_uniqueFactorizationMonoid_powerSeries_of_sq_eq (prime_z prm)
    (z_not_dvd_y prm) (y_dvd_of_dvd_mul_z prm) (x_not_mem prm) (rel prm)

end DartLean.R_132.Samuel
