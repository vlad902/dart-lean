module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Elements integral over `A⟦X⟧`, represented in `K⟦X⟧`

Let `A` be a domain with fraction field `K`. The fraction field `L` of `A⟦X⟧` embeds into the
fraction field of `K⟦X⟧`, extending `PowerSeries.map (algebraMap A K) : A⟦X⟧ → K⟦X⟧`. Since
`K⟦X⟧` is a discrete valuation ring (hence integrally closed), any `x ∈ L` integral over `A⟦X⟧`
is represented by a power series `ŵ ∈ K⟦X⟧` that is itself integral over `A⟦X⟧` (via `map`) and
has a nonzero "denominator" `g ∈ A⟦X⟧` with `g ŵ ∈ A⟦X⟧`. This gives the criterion
`DartLean.isIntegrallyClosed_powerSeries_of_forall`: `A⟦X⟧` is integrally closed as soon as every
such `ŵ` has all its coefficients in `A`.

We also record some general facts about the image of `PowerSeries.map f` (membership is
coefficientwise; it is stable under cancelling powers of `X`), and the reduction of a nonzero
denominator `g` to one with `g(0) ≠ 0` (`DartLean.exists_constantCoeff_ne_zero_mul_mem_range`).
-/

@[expose] public section

namespace DartLean

open PowerSeries

section Generic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A power series lies in the image of `PowerSeries.map f` iff each coefficient lies in the image
of `f`. -/
theorem powerSeries_mem_range_map_iff (f : R →+* S) (F : S⟦X⟧) :
    F ∈ (PowerSeries.map f).range ↔ ∀ n, coeff n F ∈ f.range := by
  constructor
  · rintro ⟨G, rfl⟩ n
    exact ⟨coeff n G, by simp⟩
  · intro h
    choose g hg using h
    exact ⟨PowerSeries.mk g, by ext n; simp [hg]⟩

/-- Powers of `X` can be cancelled inside the image of `PowerSeries.map f`. -/
theorem powerSeries_mem_range_map_of_X_pow_mul (f : R →+* S) {F : S⟦X⟧} (k : ℕ)
    (h : X ^ k * F ∈ (PowerSeries.map f).range) : F ∈ (PowerSeries.map f).range := by
  rw [powerSeries_mem_range_map_iff] at h ⊢
  intro n
  simpa [coeff_X_pow_mul'] using h (n + k)

/-- A nonzero power series is `X ^ k` times one with nonzero constant coefficient. -/
theorem powerSeries_exists_eq_X_pow_mul {F : R⟦X⟧} (hF : F ≠ 0) :
    ∃ (k : ℕ) (G : R⟦X⟧), F = X ^ k * G ∧ constantCoeff G ≠ 0 :=
  ⟨F.order.toNat, F.divXPowOrder, X_pow_order_mul_divXPowOrder.symm, by
    rwa [Ne, constantCoeff_divXPowOrder_eq_zero_iff]⟩

/-- If the coefficients of `F` vanish below `m`, then `coeff m (F * G) = coeff m F * G(0)`. -/
theorem powerSeries_coeff_mul_of_forall_lt {F : R⟦X⟧} (G : R⟦X⟧) {m : ℕ}
    (h : ∀ j < m, coeff j F = 0) : coeff m (F * G) = coeff m F * constantCoeff G := by
  obtain ⟨F', rfl⟩ := X_pow_dvd_iff.mpr h
  rw [mul_assoc, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [coeff_zero_eq_constantCoeff]

/-- Reduction to denominators with nonzero constant term: if `g ≠ 0` and `map f g * w` lies in
the image of `map f`, then so does `map f g' * w` for some `g'` with `g'(0) ≠ 0` (cancel the
`X`-adic order of `g`). -/
theorem exists_constantCoeff_ne_zero_mul_mem_range (f : R →+* S) {g : R⟦X⟧} (hg : g ≠ 0)
    {w : S⟦X⟧} (h : PowerSeries.map f g * w ∈ (PowerSeries.map f).range) :
    ∃ g' : R⟦X⟧, constantCoeff g' ≠ 0 ∧ PowerSeries.map f g' * w ∈ (PowerSeries.map f).range := by
  obtain ⟨k, g', rfl, hg'⟩ := powerSeries_exists_eq_X_pow_mul hg
  refine ⟨g', hg', powerSeries_mem_range_map_of_X_pow_mul f k ?_⟩
  simpa [map_mul, map_pow, map_X, mul_assoc] using h

end Generic

section Criterion

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- **Representation criterion (Q1).** Let `A` be a domain with fraction field `K`. If every
`ŵ ∈ K⟦X⟧` that is integral over `A⟦X⟧` (via `PowerSeries.map`) and admits a nonzero `g ∈ A⟦X⟧`
with `g ŵ ∈ A⟦X⟧` already lies in `A⟦X⟧`, then `A⟦X⟧` is integrally closed. -/
theorem isIntegrallyClosed_powerSeries_of_forall
    (h : ∀ w : K⟦X⟧, IsIntegral A⟦X⟧ w →
      (∃ g : A⟦X⟧, g ≠ 0 ∧
        PowerSeries.map (algebraMap A K) g * w ∈ (PowerSeries.map (algebraMap A K)).range) →
      w ∈ (PowerSeries.map (algebraMap A K)).range) :
    IsIntegrallyClosed A⟦X⟧ := by
  let L := FractionRing A⟦X⟧
  let M := FractionRing K⟦X⟧
  let μ : A⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (algebraMap A K)
  have hμ : Function.Injective μ :=
    PowerSeries.map_injective _ (IsFractionRing.injective A K)
  let ι : A⟦X⟧ →+* M := (algebraMap K⟦X⟧ M).comp μ
  have hι : Function.Injective ι := (IsFractionRing.injective K⟦X⟧ M).comp hμ
  let φ : L →+* M := IsFractionRing.lift hι
  have hφ : ∀ a, φ (algebraMap A⟦X⟧ L a) = ι a := IsFractionRing.lift_algebraMap hι
  rw [isIntegrallyClosed_iff L]
  intro x hx
  obtain ⟨p, hpm, hp⟩ := hx
  -- the image of `x` in `M` is integral over `K⟦X⟧`, hence comes from some `w : K⟦X⟧`
  have hpφ : ∀ y : L, φ (p.eval₂ (algebraMap A⟦X⟧ L) y) = p.eval₂ ι (φ y) := by
    intro y
    rw [Polynomial.hom_eval₂]
    congr 1
    ext a
    exact hφ a
  have hint : IsIntegral K⟦X⟧ (φ x) := by
    refine ⟨p.map μ, hpm.map μ, ?_⟩
    rw [Polynomial.eval₂_map]
    change p.eval₂ ι (φ x) = 0
    rw [← hpφ, hp, map_zero]
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hevw : ∀ y : K⟦X⟧, algebraMap K⟦X⟧ M (p.eval₂ μ y) = p.eval₂ ι (algebraMap K⟦X⟧ M y) := by
    intro y
    rw [Polynomial.hom_eval₂]
  -- `w` is integral over `A⟦X⟧`
  have hwint : IsIntegral A⟦X⟧ w := by
    refine ⟨p, hpm, ?_⟩
    apply IsFractionRing.injective K⟦X⟧ M
    change algebraMap K⟦X⟧ M (p.eval₂ μ w) = algebraMap K⟦X⟧ M 0
    rw [hevw, hw, ← hpφ, hp, map_zero, map_zero]
  -- a nonzero denominator
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A⟦X⟧) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hden : μ s * w ∈ μ.range := by
    refine ⟨a, ?_⟩
    apply IsFractionRing.injective K⟦X⟧ M
    rw [map_mul, hw]
    have hsL : algebraMap A⟦X⟧ L s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    have : φ (algebraMap A⟦X⟧ L a / algebraMap A⟦X⟧ L s) * φ (algebraMap A⟦X⟧ L s) =
        φ (algebraMap A⟦X⟧ L a) := by
      rw [← map_mul, div_mul_cancel₀ _ hsL]
    rw [hφ, hφ] at this
    change ι a = _
    rw [← this, mul_comm]
    rfl
  obtain ⟨b, hb⟩ := h w hwint ⟨s, hs0, hden⟩
  refine ⟨b, ?_⟩
  apply φ.injective
  rw [hφ, ← hw]
  change algebraMap K⟦X⟧ M (μ b) = _
  rw [hb]

/-- Variant of `isIntegrallyClosed_powerSeries_of_forall` with the conclusion stated
coefficientwise and the denominator normalised to `g(0) ≠ 0`. -/
theorem isIntegrallyClosed_powerSeries_of_forall_coeff
    (h : ∀ w : K⟦X⟧, IsIntegral A⟦X⟧ w → ∀ g : A⟦X⟧, constantCoeff g ≠ 0 →
      PowerSeries.map (algebraMap A K) g * w ∈ (PowerSeries.map (algebraMap A K)).range →
      ∀ n, coeff n w ∈ (algebraMap A K).range) :
    IsIntegrallyClosed A⟦X⟧ := by
  refine isIntegrallyClosed_powerSeries_of_forall (K := K) fun w hw ⟨g, hg, hgw⟩ => ?_
  obtain ⟨g', hg', hg'w⟩ := exists_constantCoeff_ne_zero_mul_mem_range _ hg hgw
  exact (powerSeries_mem_range_map_iff _ _).mpr (h w hw g' hg' hg'w)

end Criterion

end DartLean
