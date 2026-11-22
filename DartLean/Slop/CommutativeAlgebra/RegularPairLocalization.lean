module

public import DartLean.Slop.CommutativeAlgebra.NormalityCriterion

@[expose] public section

namespace DartLean

/-! # Regular pairs localize

If `x, y` is a regular pair on a domain `C` and `S` is a localization of `C` at a submonoid of
nonzerodivisors, then the images of `x, y` form a regular pair on `S`.  This is what
`isNormalRing_of_forall_isPrime` (Stacks 0C22) consumes: it asks for a regular pair inside
`Localization.AtPrime Q`, while the pair is naturally produced upstairs. -/

theorem isRegularPair_localization {C : Type*} [CommRing C] [IsDomain C] {x y : C}
    (h : IsRegularPair x y) (hx : x ≠ 0) {M : Submonoid C} (hM : M ≤ nonZeroDivisors C)
    (S : Type*) [CommRing S] [Algebra C S] [IsLocalization M S] :
    IsRegularPair (algebraMap C S x) (algebraMap C S y) := by
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  have hinj : Function.Injective (algebraMap C S) := IsLocalization.injective S hM
  have hx0 : algebraMap C S x ≠ 0 := fun hc => hx (hinj (by rw [hc, map_zero]))
  refine ⟨fun a b hab => mul_left_cancel₀ hx0 hab, fun u hu => ?_⟩
  obtain ⟨v, hv⟩ := hu
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M u
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj M v
  have hC : y * (a * t) = x * (b * s) := by
    refine hinj ?_
    simp only [map_mul]
    calc algebraMap C S y * (algebraMap C S a * algebraMap C S t)
        = (algebraMap C S y * u) * algebraMap C S s * algebraMap C S t := by
          rw [← hs]; ring
      _ = (algebraMap C S x * v) * algebraMap C S t * algebraMap C S s := by rw [hv]; ring
      _ = algebraMap C S x * (algebraMap C S b * algebraMap C S s) := by rw [← ht]; ring
  obtain ⟨c, hc⟩ := h.dvd_of_dvd_mul (a * t) ⟨b * s, hC⟩
  obtain ⟨w, hw⟩ := (IsLocalization.map_units S (⟨(s : C) * t, (s * t).property⟩ : M)).exists_right_inv
  refine ⟨algebraMap C S c * w, ?_⟩
  have hst : algebraMap C S ((s : C) * (t : C)) * w = 1 := hw
  calc u = u * (algebraMap C S ((s : C) * (t : C)) * w) := by rw [hst, mul_one]
    _ = (u * algebraMap C S s) * algebraMap C S t * w := by rw [map_mul]; ring
    _ = algebraMap C S (a * t) * w := by rw [hs, map_mul]
    _ = algebraMap C S x * (algebraMap C S c * w) := by rw [hc, map_mul]; ring

end DartLean
