module

public import DartLean.Slop.RingProperties.P_135.Def
public import DartLean.Slop.Rings.R_100.Regular
public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.Slop.Excellence.SemilocalGRingJ2
public import DartLean.Slop.Excellence.FiniteJ0ModelsCriteria

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000100 × PROP_000135` (quasi-excellent): **has**

**G-ring.**  `R` is Noetherian, and each `R_p` is `ℚ[x]_q` with `q ⊆ P_i`, which (as in
`R_100.isRegularLocalRing_atPrime_of_le_P`) is a localization of `K[x_j ∣ j ∈ I_i]`,
`K = ℚ(x_j ∣ j ∉ I_i)`, a finite-type algebra over a field, hence a G-ring
(`isGrothendieckRing_of_finiteType_field`).

**J-2** (Stacks 07PC, `isJ2_of_forall_hasFiniteJ0Models`).  For `p ≠ 0`, `R ⧸ p` is a G-ring
(`IsGrothendieckRing.quotient`) with finitely many maximal ideals (finite character), hence J-2
(`isJ2_of_isGrothendieckRing_of_finite_maximal`) and has finite J-0 models.  For `p = 0`,
`R ⧸ 0 ≅ R` is regular, hence J-0, of characteristic zero, so it has finite J-0 models by
Stacks 07PB (`FiniteJ0Models.hasFiniteJ0Models_of_isJ0_of_charZero`). -/

namespace R_100

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (prm : R_100.Param)

/-- Formal fibres of `ℚ[x]_q` (`q ⊆ P_i`) are geometrically regular. -/
theorem hgff_atPrime_of_le_P (i : ℕ) (q : Ideal R_100Poly) [hq : q.IsPrime]
    (hle : q ≤ R_100P prm i) : HasGeometricallyRegularFormalFibers (Localization.AtPrime q) := by
  classical
  have : Finite (prm.I i) := (R_100.finite_I prm i).to_subtype
  let A := MvPolynomial ((prm.I i)ᶜ : Set ℕ) ℚ
  let B := MvPolynomial (prm.I i) A
  let e : R_100Poly ≃+* B := (splitVarsEquiv ℚ (prm.I i)).toRingEquiv
  let M : Submonoid B := (nonZeroDivisors A).map (C (σ := prm.I i))
  let T := MvPolynomial (prm.I i) (FractionRing A)
  have : IsLocalization M T := MvPolynomial.isLocalization _ _
  let q₁ : Ideal B := q.comap e.symm
  have : q₁.IsPrime := Ideal.comap_isPrime _ _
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
  have hft : Algebra.FiniteType (FractionRing A) T := inferInstance
  have hT : HasGeometricallyRegularFormalFibers (Localization.AtPrime pT) :=
    (isGrothendieckRing_of_finiteType_field T hft).2 pT
  have e₁ : Localization.AtPrime pT ≃+* Localization.AtPrime q₁ :=
    (IsLocalization.algEquiv q₁.primeCompl (Localization.AtPrime pT)
      (Localization.AtPrime q₁)).toRingEquiv
  have h₁ : HasGeometricallyRegularFormalFibers (Localization.AtPrime q₁) :=
    DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv' e₁ hT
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
  exact DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv' e₂.symm h₁

/-- **`R_100` is a G-ring.** -/
theorem isGrothendieckRing : IsGrothendieckRing (R_100 prm) := by
  have : IsNoetherianRing (R_100 prm) := R_100.isNoetherianRing prm
  refine ⟨this, fun p _ => ?_⟩
  obtain ⟨i, hi⟩ := R_100.exists_comap_le_P prm p (Ideal.IsPrime.ne_top ‹_›)
  have : (p.comap (algebraMap R_100Poly (R_100 prm))).IsPrime := Ideal.comap_isPrime _ _
  have h := hgff_atPrime_of_le_P prm i _ hi
  have : IsLocalization.AtPrime (Localization.AtPrime p)
      (p.comap (algebraMap R_100Poly (R_100 prm))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (S_100 prm)
      (Localization.AtPrime p) p
  exact DartLean.HasGeometricallyRegularFormalFibers.of_ringEquiv' (IsLocalization.algEquiv
    (p.comap (algebraMap R_100Poly (R_100 prm))).primeCompl
    (Localization.AtPrime (p.comap (algebraMap R_100Poly (R_100 prm))))
    (Localization.AtPrime p)).toRingEquiv h

/-- `R ⧸ p`, `p ≠ 0`, has finitely many maximal ideals. -/
theorem finite_maximal_quotient (p : Ideal (R_100 prm)) (hp : p ≠ ⊥) :
    {m : Ideal (R_100 prm ⧸ p) | m.IsMaximal}.Finite := by
  obtain ⟨a, hap, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  refine ((R_100.finite_maximal_mem prm a ha0).preimage
    (f := fun m : Ideal (R_100 prm ⧸ p) => m.comap (Ideal.Quotient.mk p)) ?_).subset ?_
  · intro m₁ _ m₂ _ h
    have := congrArg (Ideal.map (Ideal.Quotient.mk p)) h
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at this
  · intro m hm
    refine ⟨Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective (H := hm), ?_⟩
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hap]
    exact Ideal.zero_mem _

theorem charZero : CharZero (R_100 prm) :=
  charZero_of_injective_algebraMap (R := R_100Poly)
    (IsLocalization.injective (R_100 prm) (R_100.S_100_le_nonZeroDivisors prm))

/-- **`R_100` is J-2.** -/
theorem isJ2 : IsJ2 (R_100 prm) := by
  have : IsNoetherianRing (R_100 prm) := R_100.isNoetherianRing prm
  have hG := isGrothendieckRing prm
  refine isJ2_of_forall_hasFiniteJ0Models fun p _ => ?_
  by_cases hp : p = ⊥
  · subst hp
    have : CharZero (R_100 prm) := charZero prm
    have : CharZero (R_100 prm ⧸ (⊥ : Ideal (R_100 prm))) :=
      charZero_of_injective_algebraMap (R := R_100 prm) (by
        intro x y h
        exact sub_eq_zero.mp (by simpa using (Ideal.Quotient.eq.mp h)))
    have : IsRegularRing (R_100 prm) := R_100.isRegularRing prm
    have hreg : IsRegularRing (R_100 prm ⧸ (⊥ : Ideal (R_100 prm))) :=
      IsRegularRing.of_ringEquiv (RingEquiv.quotientBot (R_100 prm)).symm
    refine FiniteJ0Models.hasFiniteJ0Models_of_isJ0_of_charZero _ ?_
    refine ⟨Set.univ, isOpen_univ, ⟨_, Set.mem_univ ⟨⊥, Ideal.isPrime_bot⟩⟩, fun q _ => ?_⟩
    exact IsRegularRing.isRegularLocalRing_localization q.asIdeal
  · exact FiniteJ0Models.hasFiniteJ0Models_of_isJ2 _
      (isJ2_of_isGrothendieckRing_of_finite_maximal _ (hG.quotient p)
        (finite_maximal_quotient prm p hp))

end R_100

/-- **`RING_000100` is quasi-excellent.** -/
@[dart_ring_property]
theorem P_135_R_100 (prm : R_100.Param) : P_135 (R_100 prm) := by
  dsimp [P_135]
  exact ⟨⟨⟨mul_comm⟩⟩, R_100.isGrothendieckRing prm, R_100.isJ2 prm⟩

end DartLean
