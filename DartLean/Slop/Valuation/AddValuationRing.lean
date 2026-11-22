module

public import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public section

namespace DartLean

/-! # The valuation subring of an additive valuation

Mathlib has `Valuation.integer` for a multiplicatively-written valuation, but no additive
counterpart.  `addValuationRing v` is `{a | 0 ≤ v a}`, the valuation ring of an
`AddValuation`, which is what a valuation given by an ordered *additive* value group
(`ℤⁿ` lexicographic, say) hands you directly.

Used by `RING_000099`.
-/

/-- The valuation ring `{a | 0 ≤ v a}` of an additive valuation `v`. -/
def addValuationRing {K : Type*} [Field K] {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ]
    (v : AddValuation K Γ) : Subring K where
  carrier := {a | (0 : Γ) ≤ v a}
  zero_mem' := by simp [AddValuation.map_zero]
  one_mem' := by simp [AddValuation.map_one]
  add_mem' ha hb := le_trans (le_min ha hb) (AddValuation.map_add v _ _)
  neg_mem' ha := by rwa [Set.mem_ofPred_eq, AddValuation.map_neg]
  mul_mem' ha hb := by
    rw [Set.mem_ofPred_eq, AddValuation.map_mul]
    exact add_nonneg ha hb

theorem mem_addValuationRing_iff {K : Type*} [Field K] {Γ : Type*}
    [LinearOrderedAddCommMonoidWithTop Γ] (v : AddValuation K Γ) (a : K) :
    a ∈ addValuationRing v ↔ (0 : Γ) ≤ v a := Iff.rfl

/-! ### Divisibility in the valuation ring, via the value group -/

/-- If `v a ≤ v b` and `a ≠ 0`, then `a ∣ b` in the valuation ring: `b / a` has valuation
`v b - v a ≥ 0`, hence lies in the ring, and witnesses the division. -/
theorem addValuationRing_dvd_of_le {K : Type*} [Field K] {Γ : Type*}
    [LinearOrderedAddCommGroupWithTop Γ] (v : AddValuation K Γ)
    {a b : ↥(addValuationRing v)} (ha : (a : K) ≠ 0) (hle : v (a : K) ≤ v (b : K)) :
    a ∣ b := by
  have hane : v (a : K) ≠ ⊤ := (AddValuation.ne_top_iff v).mpr ha
  have hc : (0 : Γ) ≤ v ((b : K) / (a : K)) := by
    rw [AddValuation.map_div,
      ← LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top hane]
    exact (LinearOrderedAddCommGroupWithTop.sub_le_sub_iff_left_of_ne_top hane).mpr hle
  refine ⟨⟨(b : K) / (a : K), hc⟩, ?_⟩
  apply Subtype.ext
  change (b : K) = (a : K) * ((b : K) / (a : K))
  field_simp

/-- **Divisibility only increases the valuation**: if `a ∣ b` in the valuation ring, `v a ≤ v b`.
Converse direction to `addValuationRing_dvd_of_le`, used to show the valuation ring is not
Noetherian when its value group isn't (`not_P_65_left_R_99`). -/
theorem addValuationRing_le_of_dvd {K : Type*} [Field K] {Γ : Type*}
    [LinearOrderedAddCommGroupWithTop Γ] (v : AddValuation K Γ)
    {a b : ↥(addValuationRing v)} (hdvd : a ∣ b) : v (a : K) ≤ v (b : K) := by
  obtain ⟨c, rfl⟩ := hdvd
  have : (↑(a * c) : K) = (a : K) * (c : K) := rfl
  rw [this, AddValuation.map_mul]
  exact le_add_of_nonneg_right c.property

/-- **`K` is the field of fractions of the valuation ring of an `AddValuation`**: for `x ≠ 0`,
`v x ≥ 0` or `v x⁻¹ = -v x ≥ 0`, so `x` or `x⁻¹` lies in the ring. Used to relate `FractionRing
(addValuationRing v)` to `K` itself, e.g. for the Goldman-domain cell of `RING_000099`. -/
theorem isFractionRing_addValuationRing {K : Type*} [Field K] {Γ : Type*}
    [LinearOrderedAddCommGroupWithTop Γ] (v : AddValuation K Γ) :
    IsFractionRing (addValuationRing v) K := by
  refine isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective ?_ ?_
  · intro x
    by_cases hx : (0 : Γ) ≤ v x
    · exact ⟨⟨x, hx⟩, Or.inl rfl⟩
    · have hxlt : v x < 0 := not_le.mp hx
      have : (0 : Γ) ≤ v x⁻¹ := by
        rw [AddValuation.map_inv]
        exact (LinearOrderedAddCommGroupWithTop.neg_pos.mpr (Or.inl hxlt)).le
      exact ⟨⟨x⁻¹, this⟩, Or.inr rfl⟩
  · exact fun a b hab => Subtype.ext hab

/-- **The valuation ring of an additive valuation is a chain ring** (`PreValuationRing`): for
`a, b` in the ring, whichever has the smaller valuation divides the other. Needs no assumption on
`v`'s value group beyond `Field K` and `Γ` being a `LinearOrderedAddCommGroupWithTop`. -/
theorem preValuationRing_addValuationRing {K : Type*} [Field K] {Γ : Type*}
    [LinearOrderedAddCommGroupWithTop Γ] (v : AddValuation K Γ) :
    PreValuationRing (addValuationRing v) := by
  refine ⟨fun a b => ?_⟩
  by_cases ha : (a : K) = 0
  · exact ⟨0, Or.inr (Subtype.ext (by simp [ha]))⟩
  by_cases hb : (b : K) = 0
  · exact ⟨0, Or.inl (Subtype.ext (by simp [hb]))⟩
  rcases le_total (v (a : K)) (v (b : K)) with hle | hle
  · obtain ⟨c, hc⟩ := addValuationRing_dvd_of_le v ha hle
    exact ⟨c, Or.inl hc.symm⟩
  · obtain ⟨c, hc⟩ := addValuationRing_dvd_of_le v hb hle
    exact ⟨c, Or.inr hc.symm⟩

/-- **An element of positive valuation is not a unit of the valuation ring**: if `a * b = 1` then
`v a + v b = 0`, and both `v a, v b ≥ 0` forces `v a ≤ v a + v b = 0`, hence `v a = 0`. -/
theorem not_isUnit_of_val_ne_zero {K : Type*} [Field K] {Γ : Type*}
    [LinearOrderedAddCommGroupWithTop Γ] (v : AddValuation K Γ)
    {a : ↥(addValuationRing v)} (ha : v (a : K) ≠ 0) : ¬ IsUnit a := by
  rw [isUnit_iff_exists]
  rintro ⟨b, hab, -⟩
  have hab' : (a : K) * (b : K) = 1 := by exact_mod_cast hab
  have hsum : v (a : K) + v (b : K) = 0 := by
    rw [← AddValuation.map_mul, hab', AddValuation.map_one]
  have h1 : (0 : Γ) ≤ v (a : K) := a.property
  have h2 : (0 : Γ) ≤ v (b : K) := b.property
  have hxle : v (a : K) ≤ 0 := by
    calc v (a : K) ≤ v (a : K) + v (b : K) := le_add_of_nonneg_right h2
    _ = 0 := hsum
  exact ha (le_antisymm hxle h1)

end DartLean
