module

public import DartLean.Slop.Rings.R_153.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

/-- The units of `R_153 = {f ∈ ℚ(i)[[x; σ]] : f₀ ∈ V₁}` are the series whose constant term is a
unit of `V₁`: nonzero with inverse again in `V₁`. -/
theorem R_153_mem_units_iff (f : R_153) :
    f ∈ units R_153 ↔ (((R_153Sub.subtype f).coeff 0 : GaussRat) : ℂ) ≠ 0 ∧
      (((R_153Sub.subtype f).coeff 0 : GaussRat) : ℂ)⁻¹ ∈ V₁ := by
  let f' : ↥R_153Sub := f
  change IsUnit f' ↔ _
  set F : R_153Series := R_153Sub.subtype f with hF
  constructor
  · intro hf
    obtain ⟨g, hg⟩ : ∃ g : ↥R_153Sub, f' * g = 1 := hf.exists_right_inv
    have h1 : F.coeff 0 * (g : R_153Series).coeff 0 = 1 := by
      have := congrArg (fun h : ↥R_153Sub => (h : R_153Series).coeff 0) hg
      simpa [F, SkewPowerSeries.coeff_zero_mul] using this
    have h1' : ((F.coeff 0 : GaussRat) : ℂ) * (((g : R_153Series).coeff 0 : GaussRat) : ℂ) = 1 := by
      rw [← Subring.coe_mul, h1, Subring.coe_one]
    refine ⟨left_ne_zero_of_mul_eq_one h1', ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1']
    exact g.property
  · rintro ⟨h0, hV⟩
    obtain ⟨g, hfg, hg0⟩ := SkewPowerSeries.exists_mul_eq_one_of_constantCoeff
      (f := F) (β := gaussRatInv (F.coeff 0)) (mul_gaussRatInv h0)
    obtain ⟨k, hgk, -⟩ := SkewPowerSeries.exists_mul_eq_one_of_constantCoeff
      (f := g) (β := F.coeff 0) (by rw [hg0, gaussRatInv_mul h0])
    have hfk : F = k := by
      calc F = F * (g * k) := by rw [hgk, mul_one]
        _ = k := by rw [← mul_assoc, hfg, one_mul]
    have hgmem : g ∈ R_153Sub := by
      rw [mem_R_153Sub, hg0, coe_gaussRatInv h0]; exact hV
    refine ⟨⟨f', ⟨g, hgmem⟩, Subtype.ext hfg, Subtype.ext ?_⟩, rfl⟩
    change g * F = 1
    rw [hfk]; exact hgk

/-- `units R_153` as a set (`R_153_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_153_units_eq :
    (units R_153 : Set R_153) =
      {f : R_153 | (((R_153Sub.subtype f).coeff 0 : GaussRat) : ℂ) ≠ 0 ∧
        (((R_153Sub.subtype f).coeff 0 : GaussRat) : ℂ)⁻¹ ∈ V₁} :=
  Set.ext fun y => R_153_mem_units_iff (f := y)

/-- **The non-units of `V₁ = ℤ[i]_(2-i)` are the multiples of `2 - i`.** -/
theorem V₁_not_unit_iff {z : ℂ} (hz : z ∈ V₁) :
    ¬ (z ≠ 0 ∧ z⁻¹ ∈ V₁) ↔ ∃ v ∈ V₁, z = ((piGauss : GaussianInt) : ℂ) * v := by
  have hp0 : ((piGauss : GaussianInt) : ℂ) ≠ 0 := by
    intro h
    have : piGauss = 0 := GaussianInt.toComplex_injective (by simpa using h)
    exact prime_piGauss.ne_zero this
  constructor
  · intro h
    obtain ⟨a, b, hb, hab⟩ := hz
    have hb0 : ((b : GaussianInt) : ℂ) ≠ 0 := by
      intro h0
      have : b = 0 := GaussianInt.toComplex_injective (by simpa using h0)
      exact hb (this ▸ dvd_zero _)
    by_cases hpa : piGauss ∣ a
    · obtain ⟨a', rfl⟩ := hpa
      refine ⟨((a' : GaussianInt) : ℂ) / (b : ℂ), ⟨a', b, hb, by field_simp⟩, ?_⟩
      rw [GaussianInt.toComplex_mul] at hab
      field_simp
      linear_combination hab
    · exfalso
      apply h
      have hz0 : z ≠ 0 := by
        rintro rfl
        apply hpa
        have : a = 0 := GaussianInt.toComplex_injective (by simpa using hab.symm)
        rw [this]
        exact dvd_zero _
      refine ⟨hz0, ⟨b, a, hpa, ?_⟩⟩
      rw [← hab]
      field_simp
  · rintro ⟨v, hv, rfl⟩ ⟨h0, hinv⟩
    have hv0 : v ≠ 0 := right_ne_zero_of_mul h0
    have hmem : (((piGauss : GaussianInt) : ℂ))⁻¹ ∈ V₁ := by
      have := V₁.mul_mem hv hinv
      convert this using 1
      field_simp
    refine notMem_gaussLoc prime_piGauss (a := 1) (b := piGauss) dvd_rfl
      (fun h => prime_piGauss.not_isUnit (isUnit_of_dvd_one h)) ?_ hmem
    simp [hp0]

/-- A series of `R_153` is a non-unit iff its constant term lies in `(2 - i)·V₁`. -/
theorem R_153_not_isUnit_iff (f : R_153) :
    ¬ IsUnit f ↔ ∃ v ∈ V₁, (((R_153Sub.subtype f).coeff 0 : GaussRat) : ℂ) =
      ((piGauss : GaussianInt) : ℂ) * v := by
  exact (not_congr (R_153_mem_units_iff f)).trans (V₁_not_unit_iff f.property)

/-- `R_153` is a **local ring**: its non-units (constant term in `(2 - i)·V₁`) are closed under
addition. -/
instance R_153_isLocalRing : IsLocalRing R_153 :=
  IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_iff, R_153_not_isUnit_iff] at ha hb ⊢
    obtain ⟨v, hv, hva⟩ := ha
    obtain ⟨w, hw, hwb⟩ := hb
    refine ⟨v + w, V₁.add_mem hv hw, ?_⟩
    rw [map_add, SkewPowerSeries.coeff_add, Subring.coe_add, hva, hwb, mul_add]

/-- **`SUBSET_000001` for `RING_000153`**: `J(R)` is the set of series whose constant term lies in
the maximal ideal `(2 - i)·V₁` of `V₁ = ℤ[i]_(2-i)`. -/
theorem R_153_mem_jacobson_iff (f : R_153) :
    f ∈ Ring.jacobson R_153 ↔ ∃ v ∈ V₁, (((R_153Sub.subtype f).coeff 0 : GaussRat) : ℂ) =
      ((piGauss : GaussianInt) : ℂ) * v := by
  rw [IsLocalRing.jacobson_eq_nonunitsIdeal, IsLocalRing.mem_nonunitsIdeal]
  exact R_153_not_isUnit_iff f

/-- `Ring.jacobson R_153` as a set (`R_153_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_153_jacobson_eq :
    (Ring.jacobson R_153 : Set R_153) =
      {f : R_153 | ∃ v ∈ V₁, (((R_153Sub.subtype f).coeff 0 : GaussRat) : ℂ) =
        ((piGauss : GaussianInt) : ℂ) * v} :=
  Set.ext fun y => R_153_mem_jacobson_iff (f := y)

/-- **`SUBSET_000010` for `RING_000153`**: the unique maximal (left = right) ideal of the local
ring `R_153`, the ideal of non-units, is `J(R)`. -/
theorem R_153_mem_maximalIdeal_iff (f : R_153) :
    f ∈ IsLocalRing.nonunitsIdeal R_153 ↔ ∃ v ∈ V₁,
      (((R_153Sub.subtype f).coeff 0 : GaussRat) : ℂ) = ((piGauss : GaussianInt) : ℂ) * v := by
  rw [IsLocalRing.mem_nonunitsIdeal]
  exact R_153_not_isUnit_iff f

@[dart_ring_fact]
theorem R_153_maximalIdeal_eq :
    (IsLocalRing.nonunitsIdeal R_153 : Set (R_153)) = {f | ∃ v ∈ V₁, (((R_153Sub.subtype f).coeff 0 : GaussRat) : ℂ) = ((piGauss : GaussianInt) : ℂ) * v} :=
  Set.ext (R_153_mem_maximalIdeal_iff)

end DartLean
