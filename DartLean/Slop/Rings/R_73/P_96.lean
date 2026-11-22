module

public import DartLean.Slop.Rings.R_73.CoeffRing
public import DartLean.Slop.Rings.R_73.SkewPolynomialNotQuasiDuo

@[expose] public section

namespace DartLean

open _root_.Polynomial BergO

/-! # `RING_000073` is not left quasi-duo (`PROP_000096`, left)

Fix `n = n₁ ∈ S` with `n ≠ 1`.  `F = 𝒪/Φ_n𝒪 ≅ ℚ(ζ_n)` is a field (`Φ_n` is irreducible, and every
element of `𝒪` is a polynomial over a unit), `α` descends to it (`α(Φ_n) ∈ Φ_n𝒪`), and on it
`ᾱ(X) = X² ≠ X`.  So `F` is a simple left `B`-module with `Y` acting by `ᾱ`; the annihilator of
`1` contains `Y - 1` but not `(Y - 1)X`: a maximal left ideal that is not two-sided
(`R_73.not_P_96_left_of_residue`). -/

namespace R_73

variable {prm : R_73.Param}

variable (prm) in
/-- `Φ_{n₁} ∈ 𝒪`. -/
noncomputable def phiNO : BergO prm := ofPoly (cyclotomic prm.n₁ ℚ)

variable (prm) in
/-- The maximal ideal `Φ_{n₁}𝒪`. -/
noncomputable def PN : Ideal (BergO prm) := Ideal.span {phiNO prm}

theorem PN_le_comap : PN prm ≤ (PN prm).comap alphaO := by
  rw [PN, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
  obtain ⟨w, hw⟩ := exists_alphaO_eq_mul (phiNO prm)
  rw [hw]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

variable (prm) in
/-- `ᾱ` on `𝒪/Φ_{n₁}𝒪`. -/
noncomputable def sigmaN : BergO prm ⧸ PN prm →+* BergO prm ⧸ PN prm :=
  Ideal.quotientMap (PN prm) alphaO PN_le_comap

theorem sigmaN_mk (r : BergO prm) :
    sigmaN prm (Ideal.Quotient.mk (PN prm) r)
      = Ideal.Quotient.mk (PN prm) ((SkewPolynomial.φ : BergO prm →+* BergO prm) r) := by
  rw [phi_bergO, sigmaN, Ideal.quotientMap_mk]

theorem cyclotomic_n₁_irreducible : Irreducible (cyclotomic prm.n₁ ℚ) :=
  cyclotomic.irreducible_rat (prm.pos prm.n₁_mem)

theorem cyclotomic_n₁_prime : Prime (cyclotomic prm.n₁ ℚ) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp cyclotomic_n₁_irreducible

/-- Every nonzero element of `𝒪/Φ_{n₁}𝒪` is invertible. -/
theorem exists_inv (a : BergO prm ⧸ PN prm) (ha : a ≠ 0) : ∃ b, b * a = 1 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hr : r ∉ PN prm := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hnum : r * ofPoly (val r).denom = ofPoly (val r).num :=
    val_injective (by rw [map_mul, val_ofPoly, val_ofPoly, ratFunc_mul_denom_eq_num])
  have hnd : ¬ cyclotomic prm.n₁ ℚ ∣ (val r).num := by
    rintro ⟨m, hm⟩
    refine hr (Ideal.mem_span_singleton'.mpr ⟨ofPoly m * mk _ (inv_denom_mem r), ?_⟩)
    refine val_injective ?_
    have hd0 : qToRat (val r).denom ≠ 0 := qToRat_ne_zero (val r).denom_ne_zero
    have h1 : val r * qToRat (val r).denom = qToRat (cyclotomic prm.n₁ ℚ) * qToRat m := by
      rw [ratFunc_mul_denom_eq_num, ← map_mul, ← hm]
    rw [map_mul, map_mul, val_mk, val_ofPoly, phiNO, val_ofPoly]
    field_simp
    linear_combination -h1
  obtain ⟨a, b, hab⟩ := (Irreducible.coprime_iff_not_dvd cyclotomic_n₁_irreducible).mpr hnd
  refine ⟨Ideal.Quotient.mk (PN prm) (ofPoly b * ofPoly (val r).denom), ?_⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (PN prm)), Ideal.Quotient.eq]
  refine Ideal.mem_span_singleton'.mpr ⟨-ofPoly a, ?_⟩
  have : ofPoly b * ofPoly (val r).denom * r = ofPoly b * ofPoly (val r).num := by rw [← hnum]; ring
  rw [this, phiNO, ← map_mul, ← map_one ofPoly, ← map_sub, ← map_neg, ← map_mul]
  congr 1
  linear_combination -hab

/-- `Φ_n ∤ X² - X = X·Φ₁` for `n ≠ 1`: `Φ_n` is irreducible and monic, so it would equal `X`
(but `Φ_n(0) = 1`) or `Φ₁` (but `n ≠ 1`). -/
theorem not_cyclotomic_n₁_dvd : ¬ cyclotomic prm.n₁ ℚ ∣ X ^ 2 - X := by
  have hn : 1 < prm.n₁ := by
    have := prm.pos prm.n₁_mem
    have := prm.n₁_ne_one
    omega
  have hmonic := cyclotomic.monic prm.n₁ ℚ
  intro h
  rw [show (X ^ 2 - X : ℚ[X]) = X * cyclotomic 1 ℚ by rw [cyclotomic_one]; ring] at h
  rcases cyclotomic_n₁_prime.dvd_mul.mp h with h1 | h1
  · have heq := eq_of_monic_of_associated hmonic monic_X
      (cyclotomic_n₁_irreducible.associated_of_dvd irreducible_X h1)
    have := congrArg (·.coeff 0) heq
    simp only [cyclotomic_coeff_zero ℚ hn, coeff_X_zero] at this
    exact one_ne_zero this
  · have heq := eq_of_monic_of_associated hmonic (cyclotomic.monic 1 ℚ)
      (cyclotomic_n₁_irreducible.associated_of_dvd
        (cyclotomic.irreducible_rat one_pos) h1)
    exact prm.n₁_ne_one (cyclotomic_injective heq)

/-- `ᾱ(X) ≠ X` in `𝒪/Φ_{n₁}𝒪`. -/
theorem sigmaN_X_ne :
    sigmaN prm (Ideal.Quotient.mk (PN prm) (ofPoly X))
      ≠ Ideal.Quotient.mk (PN prm) (ofPoly X) := by
  intro h
  rw [sigmaN_mk, Ideal.Quotient.eq] at h
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h
  have hval : val t * qToRat (cyclotomic prm.n₁ ℚ) = qToRat (X ^ 2 - X) := by
    have := congrArg val ht
    rw [map_mul, phiNO, val_ofPoly, map_sub, phi_bergO, val_alphaO, val_ofPoly,
      alphaRat_algebraMap] at this
    rw [this, map_sub, Polynomial.expand_X, map_pow]
  obtain ⟨p, q, hq, hpq⟩ := val_mem t prm.n₁ prm.n₁_mem
  have hpoly : p * cyclotomic prm.n₁ ℚ = (X ^ 2 - X) * q := by
    refine qToRat_injective ?_
    rw [map_mul, map_mul, ← hpq, ← hval]
    ring
  have hdvd : cyclotomic prm.n₁ ℚ ∣ (X ^ 2 - X) * q := ⟨p, by rw [← hpoly, mul_comm]⟩
  rcases cyclotomic_n₁_prime.dvd_mul.mp hdvd with h1 | h1
  · exact not_cyclotomic_n₁_dvd h1
  · exact hq h1

end R_73

open R_73 in
/-- **`RING_000073` is not left quasi-duo.** -/
@[dart_ring_property]
theorem not_P_96_left_R_73 (prm : R_73.Param) : ¬ P_96.left (R_73 prm) := fun h =>
  haveI : Nontrivial (BergO prm ⧸ PN prm) := nontrivial_of_ne _ _ sigmaN_X_ne
  R_73.not_P_96_left_of_residue (R := BergO prm) (ψ := Ideal.Quotient.mk (PN prm))
    (σ := sigmaN prm) (fun r => sigmaN_mk r) Ideal.Quotient.mk_surjective exists_inv sigmaN_X_ne
    (P_96.well_defined bergIso.symm h)

end DartLean
