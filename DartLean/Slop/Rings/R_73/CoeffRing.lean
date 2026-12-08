module

public import DartLean.Slop.Rings.R_73.BergmanReduction
public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist

@[expose] public section

namespace DartLean

open _root_.Polynomial

/-! # `RING_000073` as an honest skew polynomial ring `𝒪[Y; α]`

Bergman's `B` is defined in `Def.lean` as the subring of `A = ℚ(X)[Y; α]` of elements with all
coefficients in `𝒪 = ⋂_{n ∈ S} ℚ[X]_{(Φ_n)}`.  Since `α(𝒪) ⊆ 𝒪` (Bergman's footnote 1), `B` *is*
the skew polynomial ring `𝒪[Y; α|_𝒪]`; `bergIso` makes that literal, so general facts about
`SkewPolynomial` apply.

Facts about `𝒪` recorded here:

* `𝒪` is Noetherian (`isNoetherianRing_bergO`): it is a localization of `ℚ[X]` — every
  `r ∈ 𝒪` is `num r · (denom r)⁻¹` with `denom r` a unit of `𝒪`;
* `α(c)` and `c` are associates in `𝒪` (`exists_eq_mul_alphaO`, `exists_alphaO_eq_mul`): every
  `Φ_n` (`n ∈ S`, odd) divides `c` and `α(c)` to the same order (the multiplicity form of Bergman's
  footnote, `CyclotomicExpand.expand_two_pow_mul`);
* for `n₀ ∈ S`, `Φ_{n₀}` and `α(Φ_{n₀})` are non-units of `𝒪` (`ν_{n₀}(Φ_{n₀}⁻¹) = -1`). -/

/-- Bergman's coefficient ring `𝒪`, as a type. -/
def BergO (prm : R_73.Param) : Type := ↥(bergmanO prm)

noncomputable instance (prm : R_73.Param) : CommRing (BergO prm) :=
  inferInstanceAs (CommRing ↥(bergmanO prm))

instance (prm : R_73.Param) : IsDomain (BergO prm) := inferInstanceAs (IsDomain ↥(bergmanO prm))

variable {prm : R_73.Param}

namespace BergO

/-- The inclusion `𝒪 ↪ ℚ(X)`. -/
noncomputable def val : BergO prm →+* RatFunc ℚ := (bergmanO prm).subtype

theorem val_injective : Function.Injective (val : BergO prm →+* RatFunc ℚ) :=
  Subtype.val_injective

theorem val_mem (x : BergO prm) : val x ∈ bergmanO prm := x.property

/-- An element of `𝒪`. -/
def mk (r : RatFunc ℚ) (h : r ∈ bergmanO prm) : BergO prm := ⟨r, h⟩

@[simp] theorem val_mk (r : RatFunc ℚ) (h : r ∈ bergmanO prm) : val (mk r h) = r := rfl

/-- Polynomials lie in `𝒪`. -/
noncomputable def ofPoly : ℚ[X] →+* BergO prm :=
  qToRat.codRestrict (bergmanO prm) fun q => polynomial_mem_bergmanO q

@[simp] theorem val_ofPoly (q : ℚ[X]) : val (ofPoly (prm := prm) q) = qToRat q := rfl

end BergO

open BergO

/-- `α` restricted to `𝒪`. -/
noncomputable def alphaO : BergO prm →+* BergO prm :=
  (alphaRat.comp (bergmanO prm).subtype).codRestrict (bergmanO prm) fun x =>
    alphaRat_mem_bergmanO x.property

@[simp] theorem val_alphaO (x : BergO prm) : val (alphaO x) = alphaRat (val x) := rfl

theorem alphaO_injective : Function.Injective (alphaO : BergO prm →+* BergO prm) := fun _ _ h =>
  val_injective (alphaRat_injective (congrArg val h))

/-- `𝒪[Y; α]`: powers of `Y` act on `𝒪` by iterates of `α`. -/
noncomputable instance : MulSemiringAction (Multiplicative ℕ) (BergO prm) := alphaO.powersMulSemiringAction

theorem phi_bergO : (SkewPolynomial.φ : BergO prm →+* BergO prm) = alphaO :=
  phi_powersMulSemiringAction alphaO

theorem phi_bergO_injective : Function.Injective (SkewPolynomial.φ : BergO prm →+* BergO prm) := by
  rw [phi_bergO]; exact alphaO_injective

/-! ### `α(c)` and `c` are associates in `𝒪` -/

/-- The inverse ratio `αʲ(x)/x` of `alphaRatio_mem_bergmanO` also lies in `𝒪`. -/
theorem alphaRatio_inv_mem_bergmanO {x : ℚ[X]} (hx : x ≠ 0) (j : ℕ) :
    qToRat ((⇑expandTwo)^[j] x) * (qToRat x)⁻¹ ∈ bergmanO prm := by
  intro n hnS
  obtain ⟨m, hm⟩ := oddCyc_of_odd (prm.odd n hnS) (prm.pos hnS)
  rw [← hm]
  obtain ⟨t, y, hxy, hny⟩ := exists_pow_mul_not_dvd (oddCyc_prime m) x hx
  obtain ⟨z, hz, hnz⟩ := expandTwo_iterate_pow_mul m j t hny
  have hPne : qToRat (oddCyc m ^ t) ≠ 0 := qToRat_ne_zero (pow_ne_zero t (oddCyc_ne_zero m))
  have hYne : qToRat y ≠ 0 := qToRat_ne_zero (fun h => hny (h ▸ dvd_zero _))
  refine ⟨z, y, hny, ?_⟩
  rw [hxy, hz, map_mul, map_mul]
  field_simp

theorem eq_num_div_denom (c : RatFunc ℚ) : c = qToRat c.num / qToRat c.denom :=
  (eq_div_iff (qToRat_ne_zero c.denom_ne_zero)).mpr (ratFunc_mul_denom_eq_num c)

theorem alphaRat_eq_div (c : RatFunc ℚ) :
    alphaRat c = qToRat (expandTwo c.num) / qToRat (expandTwo c.denom) := by
  conv_lhs => rw [eq_num_div_denom c]
  rw [map_div₀, expandTwo_apply, expandTwo_apply, ← alphaRat_algebraMap, ← alphaRat_algebraMap]

/-- `c/α(c) ∈ 𝒪` for every nonzero `c ∈ ℚ(X)`. -/
theorem div_alphaRat_mem {c : RatFunc ℚ} (hc : c ≠ 0) : c * (alphaRat c)⁻¹ ∈ bergmanO prm := by
  have hnum : c.num ≠ 0 := RatFunc.num_ne_zero hc
  have h := (bergmanO prm).mul_mem (alphaRatio_mem_bergmanO hnum 1)
    (alphaRatio_inv_mem_bergmanO c.denom_ne_zero 1)
  simp only [Function.iterate_one] at h
  have h1 : qToRat (expandTwo c.num) ≠ 0 := qToRat_ne_zero (expandTwo_iterate_ne_zero 1 hnum)
  have h2 : qToRat (expandTwo c.denom) ≠ 0 :=
    qToRat_ne_zero (expandTwo_iterate_ne_zero 1 c.denom_ne_zero)
  have h3 : qToRat c.denom ≠ 0 := qToRat_ne_zero c.denom_ne_zero
  have h4 : qToRat c.num ≠ 0 := qToRat_ne_zero hnum
  convert h using 1
  rw [alphaRat_eq_div]
  nth_rewrite 1 [eq_num_div_denom c]
  field_simp

/-- `α(c)/c ∈ 𝒪` for every nonzero `c ∈ ℚ(X)`. -/
theorem alphaRat_div_mem {c : RatFunc ℚ} (hc : c ≠ 0) : alphaRat c * c⁻¹ ∈ bergmanO prm := by
  have hnum : c.num ≠ 0 := RatFunc.num_ne_zero hc
  have h := (bergmanO prm).mul_mem (alphaRatio_inv_mem_bergmanO hnum 1)
    (alphaRatio_mem_bergmanO c.denom_ne_zero 1)
  simp only [Function.iterate_one] at h
  have h1 : qToRat (expandTwo c.num) ≠ 0 := qToRat_ne_zero (expandTwo_iterate_ne_zero 1 hnum)
  have h2 : qToRat (expandTwo c.denom) ≠ 0 :=
    qToRat_ne_zero (expandTwo_iterate_ne_zero 1 c.denom_ne_zero)
  have h3 : qToRat c.denom ≠ 0 := qToRat_ne_zero c.denom_ne_zero
  have h4 : qToRat c.num ≠ 0 := qToRat_ne_zero hnum
  convert h using 1
  have hinv : c⁻¹ = qToRat c.denom / qToRat c.num := by
    rw [inv_eq_iff_eq_inv, inv_div]; exact eq_num_div_denom c
  rw [alphaRat_eq_div, hinv]
  field_simp

/-- `c ∈ 𝒪 · α(c)`. -/
theorem exists_eq_mul_alphaO (c : BergO prm) : ∃ u, c = u * alphaO c := by
  by_cases hc : c = 0
  · exact ⟨0, by rw [hc, zero_mul]⟩
  have hc' : val c ≠ 0 := fun h => hc (val_injective (by rw [h, map_zero]))
  have ha : alphaRat (val c) ≠ 0 := fun h => hc' (alphaRat_injective (by rw [h, map_zero]))
  refine ⟨mk _ (div_alphaRat_mem hc'), val_injective ?_⟩
  rw [map_mul, val_mk, val_alphaO, inv_mul_cancel_right₀ ha]

/-- `α(c) ∈ 𝒪 · c`. -/
theorem exists_alphaO_eq_mul (c : BergO prm) : ∃ w, alphaO c = w * c := by
  by_cases hc : c = 0
  · exact ⟨0, by rw [hc, map_zero, zero_mul]⟩
  have hc' : val c ≠ 0 := fun h => hc (val_injective (by rw [h, map_zero]))
  refine ⟨mk _ (alphaRat_div_mem hc'), val_injective ?_⟩
  rw [map_mul, val_mk, val_alphaO, inv_mul_cancel_right₀ hc']

/-! ### `𝒪` is Noetherian -/

/-- The reduced denominator of an element of `𝒪` is a unit of `𝒪`. -/
theorem inv_denom_mem (r : BergO prm) : (qToRat (val r).denom)⁻¹ ∈ bergmanO prm := by
  intro n hnS
  refine ⟨1, (val r).denom, not_dvd_denom_of_mem_bergmanO (val_mem r) hnS, ?_⟩
  rw [inv_mul_cancel₀ (qToRat_ne_zero (val r).denom_ne_zero), map_one]

/-- **`𝒪` is Noetherian**: an ideal `J` is generated by its polynomials `J ∩ ℚ[X]`, since
`r = num r · (denom r)⁻¹` with `(denom r)⁻¹ ∈ 𝒪`. -/
instance isNoetherianRing_bergO : IsNoetherianRing (BergO prm) := by
  refine ⟨fun J => ?_⟩
  have hJ : J = Ideal.map ofPoly (Ideal.comap ofPoly J) := by
    refine le_antisymm (fun r hr => ?_) Ideal.map_comap_le
    have hnum : ofPoly (val r).num ∈ J := by
      have : ofPoly (val r).num = r * ofPoly (val r).denom :=
        val_injective (by rw [map_mul, val_ofPoly, val_ofPoly, ratFunc_mul_denom_eq_num])
      rw [this]
      exact Ideal.mul_mem_right _ J hr
    have hr' : r = mk _ (inv_denom_mem r) * ofPoly (val r).num := by
      refine val_injective ?_
      rw [map_mul, val_mk, val_ofPoly, ← ratFunc_mul_denom_eq_num, mul_comm (val r),
        ← mul_assoc, inv_mul_cancel₀ (qToRat_ne_zero (val r).denom_ne_zero), one_mul]
    rw [hr']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hnum)
  rw [hJ]
  exact Ideal.FG.map (IsNoetherian.noetherian _) _

/-! ### `B ≅ 𝒪[Y; α]` -/

theorem val_phi (r : BergO prm) :
    val ((SkewPolynomial.φ : BergO prm →+* BergO prm) r) = (SkewPolynomial.φ : RatFunc ℚ →+* RatFunc ℚ) (val r) := by
  rw [phi_bergO, phi_eq_alphaRat, val_alphaO]

/-- `𝒪[Y; α] ↪ A`. -/
noncomputable def bergToA : SkewPolynomial (BergO prm) →+* BergmanA :=
  SkewPolynomial.mapRingHom val val_phi

theorem bergToA_mem (p : SkewPolynomial (BergO prm)) : bergToA p ∈ R_73Sub prm := fun i => by
  rw [bergToA, SkewPolynomial.coeff_mapRingHom]
  exact val_mem _

/-- `𝒪[Y; α] → B`. -/
noncomputable def bergToR73 : SkewPolynomial (BergO prm) →+* ↥(R_73Sub prm) :=
  bergToA.codRestrict (R_73Sub prm) bergToA_mem

theorem bergToR73_bijective : Function.Bijective (bergToR73 (prm := prm)) := by
  refine ⟨fun p q h => SkewPolynomial.mapRingHom_injective val val_phi val_injective
    (congrArg Subtype.val h), fun b => ?_⟩
  obtain ⟨p, hp⟩ := SkewPolynomial.exists_mapRingHom_eq val val_phi (a := b.val)
    fun m => ⟨mk _ (b.property m), rfl⟩
  exact ⟨p, Subtype.ext hp⟩

/-- **Bergman's ring is the skew polynomial ring `𝒪[Y; α]`.** -/
noncomputable def bergIso : SkewPolynomial (BergO prm) ≃+* R_73 prm :=
  RingEquiv.ofBijective bergToR73 bergToR73_bijective

/-! ### Non-units -/

variable (prm) in
/-- `Φ_{n₀} ∈ 𝒪`, for the fixed `n₀ ∈ S`. -/
noncomputable def phiO : BergO prm := ofPoly (cyclotomic prm.n₀ ℚ)

theorem phiO_ne_zero : phiO prm ≠ 0 := fun h => by
  have := congrArg val h
  rw [phiO, val_ofPoly, map_zero] at this
  exact qToRat_ne_zero (cyclotomic_ne_zero prm.n₀ ℚ) this

/-- `Φ_{n₀}` is not a unit of `𝒪`: `ν_{n₀}(Φ_{n₀}⁻¹) = -1`. -/
theorem not_isUnit_phiO : ¬ IsUnit (phiO prm) := by
  rintro ⟨u, hu⟩
  have h1 : val ((u⁻¹ : (BergO prm)ˣ) : BergO prm) * qToRat (cyclotomic prm.n₀ ℚ) = 1 := by
    rw [← val_ofPoly, ← phiO, ← hu, ← map_mul, Units.inv_mul, map_one]
  have h2 : val ((u⁻¹ : (BergO prm)ˣ) : BergO prm) = (qToRat (cyclotomic prm.n₀ ℚ))⁻¹ :=
    eq_inv_of_mul_eq_one_left h1
  exact inv_cyclotomic_notMem_bergmanO prm.n₀_mem (h2 ▸ val_mem _)

/-- `α(Φ_{n₀})` is not a unit of `𝒪` either. -/
theorem not_isUnit_alphaO_phiO : ¬ IsUnit (alphaO (phiO prm)) := fun h => by
  obtain ⟨w, hw⟩ := exists_alphaO_eq_mul (phiO prm)
  rw [hw] at h
  exact not_isUnit_phiO (isUnit_of_mul_isUnit_right h)

end DartLean
