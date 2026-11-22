module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_132.Def
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000132` is a UFD (`PROP_000114`, **has**)

`R_132 = 𝔽[x,y,z]_{(x,y,z)}/(x² + y³ + z⁷)` (`char 𝔽 = 2`).  We prove the stronger statement that
the *graded* ring `A = 𝔽[x,y,z]/(x² + y³ + z⁷)` is already a UFD; `R_132` is a localization of it.
The argument is the elementary one via **Nagata's criterion**
(`UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime`), not Samuel's derivation/class
group method:

* `A` is a domain: `x² + (y³ + z⁷)` is irreducible in `(𝔽[y,z])[x]` because in characteristic `2`
  a square has vanishing partial derivatives while `∂_y(y³ + z⁷) = y² ≠ 0`.
* `z` is a prime element of `A`: `A/(z) ≅ 𝔽[x,y]/(x² + y³)`, a domain by the same argument.
* `A[1/z] ≅ 𝔽[u,v][1/w]` with `w = u² + v³`, via `x ↦ w³u`, `y ↦ w²v`, `z ↦ w` and back
  `u ↦ x/z³`, `v ↦ y/z²` (in characteristic `2`, `x² + y³ = z⁷`, so `u² + v³ = z`).  A localization
  of a polynomial ring is a UFD.

(Samuel's point, recorded by DaRT, is that `R_132[[T]]` is *not* a UFD; that is not needed here.) -/

namespace R_132.P114

variable (prm : R_132.Param.{u})

theorem two_eq_zero_of_hom {S : Type*} [Ring S] (g : prm.F →+* S) : (2 : S) = 0 := by
  rw [← map_ofNat g 2, CharTwo.two_eq_zero, map_zero]

/-- In characteristic `2`, `X² + a` is irreducible over `𝔽[σ]` as soon as some partial derivative
of `a` is nonzero (a square `c²` has `∂(c²) = 2c∂c = 0`). -/
theorem irreducible_X_sq_add_C {σ : Type*} (a : MvPolynomial σ prm.F) (i : σ)
    (ha : pderiv i a ≠ 0) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C a : Polynomial (MvPolynomial σ prm.F)) := by
  have hmon : (Polynomial.X ^ 2 + Polynomial.C a : Polynomial (MvPolynomial σ prm.F)).Monic :=
    Polynomial.monic_X_pow_add_C _ (by norm_num)
  by_contra hcon
  rw [hmon.not_irreducible_iff_exists_add_mul_eq_coeff Polynomial.natDegree_X_pow_add_C] at hcon
  obtain ⟨c₁, c₂, hmul, hadd⟩ := hcon
  have h0 : (Polynomial.X ^ 2 + Polynomial.C a : Polynomial (MvPolynomial σ prm.F)).coeff 0 = a := by
    simp
  have h1 : (Polynomial.X ^ 2 + Polynomial.C a : Polynomial (MvPolynomial σ prm.F)).coeff 1 = 0 := by
    simp [Polynomial.coeff_X_pow]
  rw [h0] at hmul
  rw [h1] at hadd
  have two : (2 : MvPolynomial σ prm.F) = 0 := two_eq_zero_of_hom prm C
  have hc2 : c₂ = c₁ := by linear_combination -hadd - c₁ * two
  apply ha
  rw [hmul, hc2, pderiv_mul]
  linear_combination (c₁ * pderiv i c₁) * two

theorem pderiv_zero_ne_zero {n : ℕ} (b : MvPolynomial (Fin (n + 1)) prm.F)
    (hb : pderiv 0 b = 0) : pderiv 0 (X 0 ^ 3 + b) ≠ 0 := by
  intro h
  have := congrArg (eval (fun _ => (1 : prm.F))) h
  have h3 : (3 : prm.F) = 1 := by linear_combination (CharTwo.two_eq_zero (R := prm.F))
  simp [hb, h3] at this

/-- `x² + y³ + z⁷` is prime in `𝔽[x, y, z]`. -/
theorem f_132_prime : Prime (f_132 prm) := by
  have hmap : finSuccEquiv prm.F 2 (f_132 prm) =
      Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 3 + X 1 ^ 7) := by
    have h1 : (1 : Fin 3) = Fin.succ (0 : Fin 2) := rfl
    have h2 : (2 : Fin 3) = Fin.succ (1 : Fin 2) := rfl
    rw [f_132, map_add, map_add, map_pow, map_pow, map_pow, finSuccEquiv_X_zero, h1, h2,
      finSuccEquiv_X_succ, finSuccEquiv_X_succ, add_assoc, map_add, map_pow, map_pow]
  have hirr := irreducible_X_sq_add_C prm (X 0 ^ 3 + X 1 ^ 7 : MvPolynomial (Fin 2) prm.F) 0
    (pderiv_zero_ne_zero prm _ (by simp))
  exact (MulEquiv.prime_iff (finSuccEquiv prm.F 2).toRingEquiv.toMulEquiv).mp (by
    rw [show ((finSuccEquiv prm.F 2).toRingEquiv.toMulEquiv (f_132 prm)) =
      finSuccEquiv prm.F 2 (f_132 prm) from rfl, hmap]
    exact (UniqueFactorizationMonoid.irreducible_iff_prime).mp hirr)

/-- `w = x² + y³ ∈ 𝔽[x, y]`: both the cusp `A/(z)` and the denominator of the chart. -/
noncomputable def w (prm : R_132.Param.{u}) : MvPolynomial (Fin 2) prm.F := X 0 ^ 2 + X 1 ^ 3

theorem w_prime : Prime (w prm) := by
  have hmap : finSuccEquiv prm.F 1 (w prm) = Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 3) := by
    have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
    rw [w, map_add, map_pow, map_pow, finSuccEquiv_X_zero, h1, finSuccEquiv_X_succ, map_pow]
  have hirr := irreducible_X_sq_add_C prm (X 0 ^ 3 : MvPolynomial (Fin 1) prm.F) 0
    (by simpa using pderiv_zero_ne_zero prm (0 : MvPolynomial (Fin 1) prm.F) (by simp))
  exact (MulEquiv.prime_iff (finSuccEquiv prm.F 1).toRingEquiv.toMulEquiv).mp (by
    rw [show ((finSuccEquiv prm.F 1).toRingEquiv.toMulEquiv (w prm)) =
      finSuccEquiv prm.F 1 (w prm) from rfl, hmap]
    exact (UniqueFactorizationMonoid.irreducible_iff_prime).mp hirr)

end R_132.P114

instance span_f_132_isPrime (prm : R_132.Param.{u}) : (Ideal.span {f_132 prm}).IsPrime :=
  (Ideal.span_singleton_prime (R_132.P114.f_132_prime prm).ne_zero).mpr (R_132.P114.f_132_prime prm)

/-- `A_132 = 𝔽[x, y, z]/(x² + y³ + z⁷)` is a domain. -/
instance instIsDomain_A_132 (prm : R_132.Param.{u}) : IsDomain (A_132 prm) :=
  inferInstanceAs (IsDomain (R_132Poly prm ⧸ Ideal.span {f_132 prm}))

namespace R_132.P114

variable (prm : R_132.Param.{u})

/-! ### `z` is a prime element of `A_132` -/

/-- "Set `z := 0`": `𝔽[x, y, z] → 𝔽[x, y]`. -/
noncomputable def κ : R_132Poly prm →ₐ[prm.F] MvPolynomial (Fin 2) prm.F := aeval ![X 0, X 1, 0]

/-- The section `𝔽[x, y] → 𝔽[x, y, z]`. -/
noncomputable def ι : MvPolynomial (Fin 2) prm.F →ₐ[prm.F] R_132Poly prm := aeval ![X 0, X 1]

@[simp] theorem κ_X_zero : κ prm (X 0) = X 0 := by simp [κ]
@[simp] theorem κ_X_one : κ prm (X 1) = X 1 := by simp [κ]
@[simp] theorem κ_X_two : κ prm (X 2) = 0 := by simp [κ]
@[simp] theorem ι_X_zero : ι prm (X 0) = X 0 := by simp [ι]
@[simp] theorem ι_X_one : ι prm (X 1) = X 1 := by simp [ι]

theorem κ_f : κ prm (f_132 prm) = w prm := by
  simp [f_132, w]

theorem sub_ι_κ_mem (g : R_132Poly prm) :
    g - ι prm (κ prm g) ∈ Ideal.span {(X 2 : R_132Poly prm)} := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [κ, ι]
  | add p q hp hq =>
      have h : p + q - ι prm (κ prm (p + q))
          = (p - ι prm (κ prm p)) + (q - ι prm (κ prm q)) := by
        rw [map_add, map_add]; ring
      rw [h]
      exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
      fin_cases i
      · have h : p * X 0 - ι prm (κ prm (p * X 0)) = (p - ι prm (κ prm p)) * X 0 := by
          rw [map_mul, map_mul, κ_X_zero, ι_X_zero]; ring
        rw [show ((⟨0, by norm_num⟩ : Fin 3) : Fin 3) = 0 from rfl, h]
        exact Ideal.mul_mem_right _ _ hp
      · have h : p * X 1 - ι prm (κ prm (p * X 1)) = (p - ι prm (κ prm p)) * X 1 := by
          rw [map_mul, map_mul, κ_X_one, ι_X_one]; ring
        rw [show ((⟨1, by norm_num⟩ : Fin 3) : Fin 3) = 1 from rfl, h]
        exact Ideal.mul_mem_right _ _ hp
      · have h : p * X 2 - ι prm (κ prm (p * X 2)) = p * X 2 := by
          rw [map_mul, κ_X_two, mul_zero, map_zero, sub_zero]
        rw [show ((⟨2, by norm_num⟩ : Fin 3) : Fin 3) = 2 from rfl, h]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

instance span_w_isPrime : (Ideal.span {w prm}).IsPrime :=
  (Ideal.span_singleton_prime (w_prime prm).ne_zero).mpr (w_prime prm)

/-- `D = 𝔽[x, y]/(x² + y³)`, the cusp `A_132/(z)`. -/
abbrev D (prm : R_132.Param.{u}) : Type u := MvPolynomial (Fin 2) prm.F ⧸ Ideal.span {w prm}

/-- `𝔽[x, y, z] → 𝔽[x, y]/(x² + y³)`: set `z := 0`. -/
noncomputable def Θ : R_132Poly prm →+* D prm :=
  (Ideal.Quotient.mk (Ideal.span {w prm})).comp (κ prm).toRingHom

theorem span_f_le_ker_Θ : Ideal.span {f_132 prm} ≤ RingHom.ker (Θ prm) := by
  rw [Ideal.span_le]
  rintro _ rfl
  rw [SetLike.mem_coe, RingHom.mem_ker, Θ, RingHom.comp_apply]
  change Ideal.Quotient.mk (Ideal.span {w prm}) (κ prm (f_132 prm)) = 0
  rw [κ_f, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- `A_132 → 𝔽[x, y]/(x² + y³)`. -/
noncomputable def Φ : A_132 prm →+* D prm :=
  Ideal.Quotient.lift _ (Θ prm) fun _ ha ↦ span_f_le_ker_Θ prm ha

theorem Φ_π (g : R_132Poly prm) : Φ prm (π_132 prm g) = Θ prm g := rfl

/-- `z ∈ A_132`. -/
noncomputable def zA : A_132 prm := π_132 prm (X 2)

theorem π_eq_zero_iff (g : R_132Poly prm) : π_132 prm g = 0 ↔ f_132 prm ∣ g := by
  rw [show π_132 prm = Ideal.Quotient.mk _ from rfl, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

theorem zA_ne_zero : zA prm ≠ 0 := by
  intro h
  rw [zA, π_eq_zero_iff] at h
  obtain ⟨c, hc⟩ := h
  have h3 := congrArg (eval ![(1 : prm.F), 0, 1]) hc
  simp [f_132, CharTwo.add_self_eq_zero] at h3

theorem ker_Φ : RingHom.ker (Φ prm) = Ideal.span {zA prm} := by
  refine le_antisymm (fun a ha ↦ ?_) ?_
  · obtain ⟨g, rfl⟩ := π_132_surjective prm a
    rw [RingHom.mem_ker, Φ_π, Θ, RingHom.comp_apply] at ha
    have h1 : κ prm g ∈ Ideal.span {w prm} := by
      rwa [show ((Ideal.Quotient.mk (Ideal.span {w prm})) ((κ prm).toRingHom g))
        = Ideal.Quotient.mk (Ideal.span {w prm}) (κ prm g) from rfl,
        Ideal.Quotient.eq_zero_iff_mem] at ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (sub_ι_κ_mem prm g)
    have hι : ι prm (κ prm g) = (X 0 ^ 2 + X 1 ^ 3) * ι prm c := by
      rw [hc, map_mul, w, map_add, map_pow, map_pow, ι_X_zero, ι_X_one]
    have hgc : g - X 2 * (d - X 2 ^ 6 * ι prm c) = f_132 prm * ι prm c := by
      rw [f_132]
      linear_combination hd + hι
    rw [Ideal.mem_span_singleton]
    refine ⟨π_132 prm (d - X 2 ^ 6 * ι prm c), ?_⟩
    rw [zA, ← map_mul, ← sub_eq_zero, ← map_sub, hgc, π_eq_zero_iff]
    exact dvd_mul_right _ _
  · rw [Ideal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, zA, Φ_π, Θ, RingHom.comp_apply]
    change Ideal.Quotient.mk (Ideal.span {w prm}) (κ prm (X 2)) = 0
    rw [κ_X_two, map_zero]

instance span_zA_isPrime : (Ideal.span {zA prm}).IsPrime :=
  ker_Φ prm ▸ RingHom.ker_isPrime (Φ prm)

/-- **`z` is a prime element of `A_132`.** -/
theorem zA_prime : Prime (zA prm) :=
  (Ideal.span_singleton_prime (zA_ne_zero prm)).mp (span_zA_isPrime prm)

/-! ### The chart `A_132[1/z] ≅ 𝔽[u, v][1/w]` -/

/-- `B = 𝔽[u, v][1/w]`, `w = u² + v³`. -/
abbrev B (prm : R_132.Param.{u}) : Type u := Localization.Away (w prm)

/-- `1/w ∈ B`. -/
noncomputable def iw : B prm := IsLocalization.Away.invSelf (S := B prm) (w prm)

theorem w_mul_iw : algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (w prm) * iw prm = 1 :=
  IsLocalization.Away.mul_invSelf (w prm)

/-- `x ↦ w³u`, `y ↦ w²v`, `z ↦ w`. -/
noncomputable def χ : R_132Poly prm →ₐ[prm.F] MvPolynomial (Fin 2) prm.F :=
  aeval ![w prm ^ 3 * X 0, w prm ^ 2 * X 1, w prm]

theorem χ_f : χ prm (f_132 prm) = 0 := by
  have two : (2 : MvPolynomial (Fin 2) prm.F) = 0 := two_eq_zero_of_hom prm C
  simp only [χ, f_132, map_add, map_pow, aeval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [w]
  linear_combination ((X 0 ^ 2 + X 1 ^ 3 : MvPolynomial (Fin 2) prm.F) ^ 7) * two

/-- `χ` on `A_132`. -/
noncomputable def χA : A_132 prm →+* MvPolynomial (Fin 2) prm.F :=
  Ideal.Quotient.lift _ (χ prm).toRingHom fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    change χ prm (c * f_132 prm) = 0
    rw [map_mul, χ_f, mul_zero]

/-- The chart map `A_132 → 𝔽[u, v][1/w]`. -/
noncomputable def φ : A_132 prm →+* B prm := (algebraMap (MvPolynomial (Fin 2) prm.F) (B prm)).comp (χA prm)

theorem φ_π (g : R_132Poly prm) : φ prm (π_132 prm g) = algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (χ prm g) := rfl

theorem φ_zA : φ prm (zA prm) = algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (w prm) := by
  rw [zA, φ_π]; simp [χ]

@[simp] theorem χ_X_zero : χ prm (X 0) = w prm ^ 3 * X 0 := by simp [χ]
@[simp] theorem χ_X_one : χ prm (X 1) = w prm ^ 2 * X 1 := by simp [χ]
@[simp] theorem χ_X_two : χ prm (X 2) = w prm := by simp [χ]

theorem chart_X_zero : algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (X 0) *
    algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (w prm) ^ 3 = φ prm (π_132 prm (X 0)) := by
  rw [φ_π, χ_X_zero, map_mul, map_pow, mul_comm]

theorem chart_X_one : algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (X 1) *
    algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (w prm) ^ 2 = φ prm (π_132 prm (X 1)) := by
  rw [φ_π, χ_X_one, map_mul, map_pow, mul_comm]

/-- `C = A_132[1/z]`. -/
abbrev Cz (prm : R_132.Param.{u}) : Type u := Localization.Away (zA prm)

/-- `1/z ∈ Cz`. -/
noncomputable def iz : Cz prm := IsLocalization.Away.invSelf (S := Cz prm) (zA prm)

theorem z_mul_iz : algebraMap (A_132 prm) (Cz prm) (zA prm) * iz prm = 1 :=
  IsLocalization.Away.mul_invSelf (zA prm)

/-- The inverse chart `𝔽[u, v] → A_132[1/z]`: `u ↦ x/z³`, `v ↦ y/z²`. -/
noncomputable def ψ₀ : MvPolynomial (Fin 2) prm.F →+* Cz prm :=
  eval₂Hom ((algebraMap (A_132 prm) (Cz prm)).comp ((π_132 prm).comp C))
    ![algebraMap (A_132 prm) (Cz prm) (π_132 prm (X 0)) * iz prm ^ 3,
      algebraMap (A_132 prm) (Cz prm) (π_132 prm (X 1)) * iz prm ^ 2]

@[simp] theorem ψ₀_X_zero : ψ₀ prm (X 0) =
    algebraMap (A_132 prm) (Cz prm) (π_132 prm (X 0)) * iz prm ^ 3 := by simp [ψ₀]
@[simp] theorem ψ₀_X_one : ψ₀ prm (X 1) =
    algebraMap (A_132 prm) (Cz prm) (π_132 prm (X 1)) * iz prm ^ 2 := by simp [ψ₀]

theorem rel_A : (π_132 prm (X 0)) ^ 2 + (π_132 prm (X 1)) ^ 3 = (zA prm) ^ 7 := by
  have two : (2 : A_132 prm) = 0 := two_eq_zero_of_hom prm ((π_132 prm).comp C)
  have hf : π_132 prm (f_132 prm) = 0 := (π_eq_zero_iff prm _).mpr dvd_rfl
  rw [f_132, map_add, map_add, map_pow, map_pow, map_pow] at hf
  rw [zA]
  linear_combination hf - (π_132 prm (X 2)) ^ 7 * two

theorem ψ₀_w : ψ₀ prm (w prm) = algebraMap (A_132 prm) (Cz prm) (zA prm) := by
  have hrel := congrArg (algebraMap (A_132 prm) (Cz prm)) (rel_A prm)
  rw [map_add, map_pow, map_pow, map_pow] at hrel
  have h := z_mul_iz prm
  simp only [ψ₀, w, map_add, map_pow, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  set a := algebraMap (A_132 prm) (Cz prm) (π_132 prm (X 0))
  set b := algebraMap (A_132 prm) (Cz prm) (π_132 prm (X 1))
  set z := algebraMap (A_132 prm) (Cz prm) (zA prm)
  set t := iz prm
  linear_combination t ^ 6 * hrel + z * (1 + z * t + (z * t) ^ 2 + (z * t) ^ 3 + (z * t) ^ 4 +
    (z * t) ^ 5) * h

theorem isUnit_ψ₀_w : IsUnit (ψ₀ prm (w prm)) := by
  rw [ψ₀_w]
  exact IsUnit.of_mul_eq_one (iz prm) (z_mul_iz prm)

/-- The inverse chart on `B`. -/
noncomputable def Ψ : B prm →+* Cz prm :=
  IsLocalization.Away.lift (S := B prm) (w prm) (isUnit_ψ₀_w prm)

theorem Ψ_algebraMap (p : MvPolynomial (Fin 2) prm.F) :
    Ψ prm (algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) p) = ψ₀ prm p :=
  IsLocalization.Away.lift_eq _ _ _

theorem Ψ_φ (a : A_132 prm) : Ψ prm (φ prm a) = algebraMap (A_132 prm) (Cz prm) a := by
  obtain ⟨g, rfl⟩ := π_132_surjective prm a
  rw [φ_π, Ψ_algebraMap]
  have hz := z_mul_iz prm
  have key : (ψ₀ prm).comp (χ prm).toRingHom = (algebraMap (A_132 prm) (Cz prm)).comp (π_132 prm) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ψ₀, χ]
    · intro i
      have hw := ψ₀_w prm
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      fin_cases i
      · rw [show ((⟨0, by norm_num⟩ : Fin 3) : Fin 3) = 0 from rfl, χ_X_zero, map_mul, map_pow,
          hw, ψ₀_X_zero]
        linear_combination (algebraMap (A_132 prm) (Cz prm) (π_132 prm (X 0))) *
          (1 + algebraMap (A_132 prm) (Cz prm) (zA prm) * iz prm +
            (algebraMap (A_132 prm) (Cz prm) (zA prm) * iz prm) ^ 2) * hz
      · rw [show ((⟨1, by norm_num⟩ : Fin 3) : Fin 3) = 1 from rfl, χ_X_one, map_mul, map_pow,
          hw, ψ₀_X_one]
        linear_combination (algebraMap (A_132 prm) (Cz prm) (π_132 prm (X 1))) *
          (1 + algebraMap (A_132 prm) (Cz prm) (zA prm) * iz prm) * hz
      · rw [show ((⟨2, by norm_num⟩ : Fin 3) : Fin 3) = 2 from rfl, χ_X_two, hw]
        rfl
  exact RingHom.congr_fun key g

theorem φ_injective : Function.Injective (φ prm) := by
  have hinj : Function.Injective (algebraMap (A_132 prm) (Cz prm)) :=
    IsLocalization.injective (Cz prm)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (zA_ne_zero prm))
  intro a b hab
  apply hinj
  rw [← Ψ_φ prm a, ← Ψ_φ prm b, hab]

/-- Every element of `𝔽[u, v]`, multiplied by a power of `w`, comes from `A_132`. -/
theorem chart_surj_aux (p : MvPolynomial (Fin 2) prm.F) :
    ∃ (a : A_132 prm) (n : ℕ), algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) p *
      algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (w prm) ^ n = φ prm a := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨π_132 prm (C r), 0, by rw [pow_zero, mul_one, φ_π]; simp [χ]⟩
  | add p q hp hq =>
      obtain ⟨a, n, ha⟩ := hp
      obtain ⟨b, m, hb⟩ := hq
      refine ⟨a * zA prm ^ m + b * zA prm ^ n, n + m, ?_⟩
      rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, φ_zA, pow_add, ← ha, ← hb]
      ring
  | mul_X p i hp =>
      obtain ⟨a, n, ha⟩ := hp
      fin_cases i
      · refine ⟨a * π_132 prm (X 0), n + 3, ?_⟩
        rw [map_mul, map_mul, ← chart_X_zero, ← ha, pow_add]
        simp only [Fin.zero_eta]
        ring
      · refine ⟨a * π_132 prm (X 1), n + 2, ?_⟩
        rw [map_mul, map_mul, ← chart_X_one, ← ha, pow_add]
        simp only [Fin.mk_one]
        ring

noncomputable instance algebra_A_B : Algebra (A_132 prm) (B prm) := (φ prm).toAlgebra

theorem algebraMap_A_B : algebraMap (A_132 prm) (B prm) = φ prm := rfl

theorem isUnit_iw : IsUnit (iw prm) :=
  IsUnit.of_mul_eq_one (algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (w prm)) (by rw [mul_comm]; exact w_mul_iw prm)

/-- **`𝔽[u, v][1/w]` is the localization of `A_132` at `z`.** -/
instance isLocalization_away_zA : IsLocalization.Away (zA prm) (B prm) := by
  refine (isLocalization_iff (M := Submonoid.powers (zA prm)) (S := B prm)).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    rw [algebraMap_A_B]
    change IsUnit (φ prm (zA prm ^ n))
    rw [map_pow, φ_zA]
    exact (IsUnit.of_mul_eq_one (iw prm) (w_mul_iw prm)).pow n
  · intro z
    obtain ⟨⟨p, ⟨m, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (M := Submonoid.powers (w prm)) z
    obtain ⟨a, n, ha⟩ := chart_surj_aux prm p
    have hwiw := w_mul_iw prm
    have hz' : z * (algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (w prm)) ^ k = algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) p := by
      rw [← map_pow]; exact hz
    have hzz : z = algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) p * iw prm ^ k := by
      calc z = z * (algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (w prm) * iw prm) ^ k := by
              rw [hwiw, one_pow, mul_one]
        _ = z * (algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (w prm)) ^ k * iw prm ^ k := by
              rw [mul_pow]; ring
        _ = algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) p * iw prm ^ k := by rw [hz']
    refine ⟨⟨a, ⟨zA prm ^ (n + k), n + k, rfl⟩⟩, ?_⟩
    rw [algebraMap_A_B]
    change z * φ prm (zA prm ^ (n + k)) = φ prm a
    rw [map_pow, φ_zA, hzz, ← ha]
    set W := algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) (w prm)
    set t := iw prm
    have e : W ^ k * t ^ k = 1 := by rw [← mul_pow, hwiw, one_pow]
    linear_combination (algebraMap (MvPolynomial (Fin 2) prm.F) (B prm) p * W ^ n) * e
  · intro x y h
    rw [algebraMap_A_B] at h
    exact ⟨1, by rw [φ_injective prm h]⟩

/-- **`A_132 = 𝔽[x, y, z]/(x² + y³ + z⁷)` is a UFD** (Nagata's criterion at the prime `z`). -/
theorem A_uniqueFactorizationMonoid : UniqueFactorizationMonoid (A_132 prm) :=
  (UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime (zA_prime prm) (B prm)).mpr
    (UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (w prm)) (B prm))

end R_132.P114

/-- **DART records `RING_000132` as a UFD** (`PROP_000114`).  The graded ring
`𝔽[x,y,z]/(x² + y³ + z⁷)` is a UFD (`R_132.P114.A_uniqueFactorizationMonoid`, via Nagata's
criterion), and `R_132` is its localization at `(x, y, z)`. -/
@[dart_ring_property]
theorem P_114_R_132 (prm : R_132.Param.{u}) : P_114 (R_132 prm) := by
  have := R_132.P114.A_uniqueFactorizationMonoid prm
  have hdom : IsDomain (Localization.AtPrime (m_132 prm)) := inferInstance
  have hufd : UniqueFactorizationMonoid (Localization.AtPrime (m_132 prm)) :=
    UniqueFactorizationMonoid.of_isLocalization (m_132 prm).primeCompl _
  dsimp [P_114, R_132]
  exact ⟨⟨⟨mul_comm⟩⟩, hdom, hufd⟩

end DartLean
