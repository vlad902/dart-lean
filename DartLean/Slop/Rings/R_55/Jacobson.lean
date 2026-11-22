module

public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Rings.R_55.Def

@[expose] public section

namespace DartLean

/-! # The Jacobson radical of `R_55 = ℤ_S`, `S = ((2) ∪ (3))ᶜ`

`R_55` is a semilocal PID with exactly the two maximal ideals `(2)` and `(3)`, so
`J(R_55) = (6)`.  Only three facts are needed downstream (`P_25`, `P_145`), and all three are
proved by hand from the localization, with no classification of the maximal ideals:

* `six_mem_jacobson_R_55` — `1 + 6·w` is always a unit, because writing `w = a/s` with
  `s` coprime to `6` gives `s·(1 + 6·w) = s + 6a`, again coprime to `6`, hence a unit;
* `two_notMem_jacobson_R_55`, `three_notMem_jacobson_R_55` — `1 − 2 = −1` is a unit but
  `1 + 2 = 3` is not, and `1 − 3 = −2` is not.
-/

/-- The image of `3` in `R_55` is not a unit (same argument as `R_55_not_isUnit_two`). -/
theorem R_55_not_isUnit_three : ¬ IsUnit (algebraMap ℤ R_55 (3 : ℤ)) := by
  intro hu
  have htop : (Ideal.span ({(3 : ℤ)} : Set ℤ)).map (algebraMap ℤ R_55) = ⊤ := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact hu
  have hdisj : Disjoint (S_55 : Set ℤ) ((Ideal.span ({(3 : ℤ)} : Set ℤ)) : Set ℤ) := by
    rw [Set.disjoint_left]
    intro n hnS hnI
    exact (mem_S_55.mp hnS).2 (Ideal.mem_span_singleton.mp hnI)
  exact (IsLocalization.map_algebraMap_ne_top_iff_disjoint S_55 R_55 _).mpr hdisj htop

/-- **`6 ∈ J(R_55)`.**  Given `w = a/s` with `s ∈ S`, multiplying `1 + 6w` by the unit `s` gives
`s + 6a`, which is again prime to `2` and `3`, hence a unit; so `1 + 6w` is a unit. -/
theorem six_mem_jacobson_R_55 : (algebraMap ℤ R_55 (6 : ℤ)) ∈ Ring.jacobson R_55 := by
  rw [mem_jacobson_iff_isUnit]
  intro y z
  obtain ⟨⟨a, s⟩, hw⟩ := IsLocalization.mk'_surjective S_55 (y * z)
  have hcomm : 1 + y * algebraMap ℤ R_55 (6 : ℤ) * z
      = 1 + algebraMap ℤ R_55 (6 : ℤ) * (y * z) := by ring
  rw [hcomm, ← hw]
  set u : R_55 := 1 + algebraMap ℤ R_55 (6 : ℤ) * IsLocalization.mk' R_55 a s with hu
  have hn : s.val + 6 * a ∈ S_55 := by
    refine ⟨fun h ↦ (mem_S_55.mp s.property).1 ?_, fun h ↦ (mem_S_55.mp s.property).2 ?_⟩
    · have : (2 : ℤ) ∣ 6 * a := ⟨3 * a, by ring⟩
      simpa using (dvd_sub h this)
    · have : (3 : ℤ) ∣ 6 * a := ⟨2 * a, by ring⟩
      simpa using (dvd_sub h this)
  have hkey : algebraMap ℤ R_55 (s.val) * u = algebraMap ℤ R_55 (s.val + 6 * a) := by
    rw [hu, mul_add, mul_one, map_add, map_mul]
    congr 1
    rw [← mul_assoc, mul_comm (algebraMap ℤ R_55 s.val) _, mul_assoc]
    rw [IsLocalization.mk'_spec']
  have hunit : IsUnit (algebraMap ℤ R_55 (s.val) * u) := by
    rw [hkey]
    exact IsLocalization.map_units R_55 ⟨_, hn⟩
  exact isUnit_of_mul_isUnit_right hunit

/-- `2 ∉ J(R_55)`: `1 + 1·2·1 = 3` is not a unit. -/
theorem two_notMem_jacobson_R_55 : (algebraMap ℤ R_55 (2 : ℤ)) ∉ Ring.jacobson R_55 := by
  rw [mem_jacobson_iff_isUnit]
  intro h
  have := h 1 1
  rw [one_mul, mul_one] at this
  refine R_55_not_isUnit_three ?_
  have h3 : (1 : R_55) + algebraMap ℤ R_55 (2 : ℤ) = algebraMap ℤ R_55 (3 : ℤ) := by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, map_add, map_one]
  rwa [h3] at this

/-- `3 ∉ J(R_55)`: `1 + (−1)·3·1 = −2` is not a unit. -/
theorem three_notMem_jacobson_R_55 : (algebraMap ℤ R_55 (3 : ℤ)) ∉ Ring.jacobson R_55 := by
  rw [mem_jacobson_iff_isUnit]
  intro h
  have := h (-1) 1
  rw [mul_one] at this
  refine R_55_not_isUnit_two ?_
  have h2 : (1 : R_55) + (-1) * algebraMap ℤ R_55 (3 : ℤ) = -(algebraMap ℤ R_55 (2 : ℤ)) := by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, show (2 : ℤ) = 2 from rfl, map_add, map_one]
    ring
  rw [h2] at this
  exact (IsUnit.neg_iff _).mp this

end DartLean
