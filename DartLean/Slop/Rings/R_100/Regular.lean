module

public import DartLean.Slop.Rings.R_100.Primes
public import DartLean.Slop.ChainConditions.NagataNoetherian
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `R_100 prm` is a regular (hence Noetherian) ring

**Local rings of `ℚ[x]` inside some `P_i`.**  Let `q ⊆ P_i` be a prime of `ℚ[x] = ℚ[x_0, x_1, …]`.
Split the variables as `I_i ⊔ I_iᶜ`: `ℚ[x] ≃ A[x_j ∣ j ∈ I_i]` with `A = ℚ[x_j ∣ j ∉ I_i]`
(`splitVarsEquiv`).  Since `q ⊆ P_i = (x_j ∣ j ∈ I_i)` and the constant coefficient kills `P_i`,
`q` meets no nonzero constant `C a`, `a ∈ A`.  So `q` survives in the localization
`A[x_I] → K[x_I]`, `K = Frac A` (`MvPolynomial.isLocalization`), and `ℚ[x]_q` is the localization of
`K[x_I]` at the extended prime.  As `I_i` is finite, `K[x_I]` is a regular ring
(`MvPolynomial.isRegularRing_of_isRegularRing`), so `ℚ[x]_q` is a regular local ring
(`R_100.isRegularLocalRing_atPrime_of_le_P`).

**`R_100 prm`.**  Every prime `p` of `R_100 prm` contracts into some `P_i`
(`R_100.exists_comap_le_P`, infinite prime avoidance), and `(R_100)_p = ℚ[x]_{p ∩ ℚ[x]}`, so
every localization of `R_100 prm` at a prime is regular local.  Nagata's finite-character
criterion (`isNoetherianRing_of_finiteCharacter`, with finite character
`R_100.finite_maximal_mem`) then makes `R_100 prm` Noetherian, hence regular.
-/

namespace R_100

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (prm : R_100.Param)

/-- Every localization of `ℚ[x]` at a prime contained in some `P_i` is a regular local ring. -/
theorem isRegularLocalRing_atPrime_of_le_P (i : ℕ) (q : Ideal R_100Poly) [hq : q.IsPrime]
    (hle : q ≤ R_100P prm i) : IsRegularLocalRing (Localization.AtPrime q) := by
  classical
  have : Finite (prm.I i) := (finite_I prm i).to_subtype
  let A := MvPolynomial ((prm.I i)ᶜ : Set ℕ) ℚ
  let B := MvPolynomial (prm.I i) A
  let e : R_100Poly ≃+* B := (splitVarsEquiv ℚ (prm.I i)).toRingEquiv
  let M : Submonoid B := (nonZeroDivisors A).map (C (σ := prm.I i))
  let T := MvPolynomial (prm.I i) (FractionRing A)
  have : IsLocalization M T := MvPolynomial.isLocalization _ _
  let q₁ : Ideal B := q.comap e.symm
  have : q₁.IsPrime := Ideal.comap_isPrime _ _
  -- `q₁` meets no nonzero constant
  have hdisj : Disjoint (M : Set B) q₁ := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hmem
    have h1 : e.symm (C a) ∈ R_100P prm i := hle hmem
    have hker : R_100P prm i ≤ RingHom.ker ((constantCoeff : B →+* A).comp e.toRingHom) := by
      rw [R_100P, Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply]
      change constantCoeff (splitVarsEquiv ℚ (prm.I i) (X j)) = 0
      rw [splitVarsEquiv_X_of_mem hj, constantCoeff_X]
    have h2 := hker h1
    simp only [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply] at h2
    change constantCoeff (e (e.symm (C a))) = 0 at h2
    rw [RingEquiv.apply_symm_apply, constantCoeff_C] at h2
    exact nonZeroDivisors.ne_zero ha h2
  let pT : Ideal T := q₁.map (algebraMap B T)
  have : pT.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M T q₁ ‹_› hdisj
  have hcomap : pT.comap (algebraMap B T) = q₁ :=
    IsLocalization.under_map_of_isPrime_disjoint M T ‹_› hdisj
  have : IsLocalization.AtPrime (Localization.AtPrime pT) q₁ := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime pT) pT
    have hpc : q₁.primeCompl = (pT.comap (algebraMap B T)).primeCompl := by
      ext x; simp [Ideal.primeCompl, hcomap]
    change IsLocalization q₁.primeCompl _
    rw [hpc]
    exact this
  have hT : IsRegularLocalRing (Localization.AtPrime pT) := inferInstance
  have e₁ : Localization.AtPrime pT ≃+* Localization.AtPrime q₁ :=
    (IsLocalization.algEquiv q₁.primeCompl (Localization.AtPrime pT)
      (Localization.AtPrime q₁)).toRingEquiv
  have h₁ : IsRegularLocalRing (Localization.AtPrime q₁) :=
    @IsRegularLocalRing.of_ringEquiv (Localization.AtPrime pT) _ hT (Localization.AtPrime q₁) _ e₁
  have hH : q.primeCompl.map (e : R_100Poly →* B) = q₁.primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change e y ∉ q₁
      simpa [q₁] using hy
    · intro hx
      refine ⟨e.symm x, ?_, by simp⟩
      change e.symm x ∉ q
      simpa [q₁] using hx
  have e₂ : Localization.AtPrime q ≃+* Localization.AtPrime q₁ :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime q) (Localization.AtPrime q₁) e hH
  exact @IsRegularLocalRing.of_ringEquiv (Localization.AtPrime q₁) _ h₁ (Localization.AtPrime q) _
    e₂.symm

/-- Every localization of `R_100 prm` at a prime is a regular local ring. -/
theorem isRegularLocalRing_localization (p : Ideal (R_100 prm)) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  obtain ⟨i, hi⟩ := exists_comap_le_P prm p (Ideal.IsPrime.ne_top ‹_›)
  have : (p.comap (algebraMap R_100Poly (R_100 prm))).IsPrime := Ideal.comap_isPrime _ _
  have h := isRegularLocalRing_atPrime_of_le_P prm i _ hi
  have : IsLocalization.AtPrime (Localization.AtPrime p)
      (p.comap (algebraMap R_100Poly (R_100 prm))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (S_100 prm)
      (Localization.AtPrime p) p
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (p.comap (algebraMap R_100Poly (R_100 prm))).primeCompl
    (Localization.AtPrime (p.comap (algebraMap R_100Poly (R_100 prm))))
    (Localization.AtPrime p)).toRingEquiv

/-- **`R_100 prm` is Noetherian** (Nagata's finite-character criterion). -/
theorem isNoetherianRing : IsNoetherianRing (R_100 prm) :=
  isNoetherianRing_of_finiteCharacter (finite_maximal_mem prm) fun m _ =>
    by have := isRegularLocalRing_localization prm m; infer_instance

/-- **`R_100 prm` is a regular ring.** -/
theorem isRegularRing : IsRegularRing (R_100 prm) :=
  { isNoetherianRing prm with
    isRegularLocalRing_localization := fun p _ => isRegularLocalRing_localization prm p }

end R_100

end DartLean
