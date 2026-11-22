module

public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.Excellence.LocalizationExcellent
public import DartLean.Slop.Rings.R_55.Def
public import DartLean.Slop.CommutativeAlgebra.GoldmanDimension
public import DartLean.Slop.Rings.R_55.Jacobson
public import DartLean.Slop.Radicals.SemilocalRefutations
public import DartLean.Slop.RingProperties.P_25.Def

@[expose] public section

/-! # `R_55`: ring-property facts

Proofs of `P_m` facts about `R_55` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000055` (`ℤ_S`, `S = ((2) ∪ (3))ᶜ`) is semilocal

DART's reason: "`R/rad(R)` is a product of two fields".  Formalized as: reduction mod `6`
factors through the localization (every `s ∈ S` is coprime to `6`, hence a unit of `ℤ/6`), giving
a surjection `red₆ : ℤ_S ↠ ℤ/6` onto a finite — hence Artinian — ring, whose kernel sits inside
`J(ℤ_S)`.  (`ℤ/6 ≅ 𝔽₂ × 𝔽₃` is DART's "product of two fields".)

The kernel bound is the only real content: if `red₆ z = 0` then for every `w` the element
`1 + w z` has numerator coprime to `6`, hence is a unit of `ℤ_S`; that is exactly
`z ∈ J(ℤ_S)` in the elementwise characterization of the Jacobson radical. -/

/-- An element of `ZMod 6` is a unit as soon as it is its own inverse; the units of `ℤ/6` are
`{1, 5}`, and both square to `1`. -/
theorem R_55_isUnit_zmod6_of_mem_S {a : ℤ} (ha : a ∈ S_55) : IsUnit ((a : ZMod 6)) := by
  have h2 : ¬ (2 : ℤ) ∣ a := (mem_S_55.mp ha).1
  have h3 : ¬ (3 : ℤ) ∣ a := (mem_S_55.mp ha).2
  have hdvd : (6 : ℤ) ∣ a * a - 1 := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, a = 6 * k + 1 ∨ a = 6 * k + 5 := ⟨a / 6, by omega⟩
    rcases hk with hk | hk
    · exact ⟨6 * k * k + 2 * k, by rw [hk]; ring⟩
    · exact ⟨6 * k * k + 10 * k + 4, by rw [hk]; ring⟩
  refine IsUnit.of_mul_eq_one ((a : ZMod 6)) ?_
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a * a - 1) 6).mpr hdvd
  push_cast at this
  linear_combination this

/-- `¬ IsUnit (a : ℤ/6)` when `2 ∣ a` or `3 ∣ a`; contrapositive form. -/
theorem R_55_mem_S_of_isUnit_zmod6 {a : ℤ} (h : IsUnit ((a : ZMod 6))) : a ∈ S_55 := by
  have key : ∀ c : ℤ, (∀ v : ZMod 6, (c : ZMod 6) * v ≠ 1) → ¬ (c : ℤ) ∣ a := by
    rintro c hc ⟨b, rfl⟩
    obtain ⟨u, hu⟩ := h
    refine hc ((b : ZMod 6) * (↑(u⁻¹ : (ZMod 6)ˣ))) ?_
    have : ((c * b : ℤ) : ZMod 6) * (↑(u⁻¹ : (ZMod 6)ˣ)) = 1 := by
      rw [← hu]; exact u.mul_inv
    push_cast at this ⊢
    rw [← mul_assoc]
    exact this
  refine ⟨key 2 (by decide), key 3 (by decide)⟩

/-- Reduction mod `6`, lifted through the localization. -/
noncomputable def R_55_red6 : R_55 →+* ZMod 6 :=
  IsLocalization.lift (M := S_55) (g := Int.castRingHom (ZMod 6))
    (fun y => R_55_isUnit_zmod6_of_mem_S y.property)

@[simp] theorem R_55_red6_algebraMap (a : ℤ) :
    R_55_red6 (algebraMap ℤ R_55 a) = (a : ZMod 6) :=
  IsLocalization.lift_eq _ a

theorem R_55_red6_surjective : Function.Surjective R_55_red6 := by
  intro t
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (n := 6) t
  exact ⟨algebraMap ℤ R_55 a, R_55_red6_algebraMap a⟩

/-- An element of `ℤ_S` whose reduction mod `6` is a unit is itself a unit. -/
theorem R_55_isUnit_of_isUnit_red6 {u : R_55} (h : IsUnit (R_55_red6 u)) : IsUnit u := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S_55 u
  have hs : IsUnit ((s : ℤ) : ZMod 6) := R_55_isUnit_zmod6_of_mem_S s.property
  have hmk : R_55_red6 (IsLocalization.mk' R_55 a s) * ((s : ℤ) : ZMod 6) = (a : ZMod 6) := by
    have := IsLocalization.mk'_spec R_55 a s
    have h2 := congrArg R_55_red6 this
    rw [map_mul, R_55_red6_algebraMap, R_55_red6_algebraMap] at h2
    exact h2
  have ha : IsUnit ((a : ZMod 6)) := hmk ▸ h.mul hs
  have haS : a ∈ S_55 := R_55_mem_S_of_isUnit_zmod6 ha
  exact IsUnit.of_mul_eq_one (IsLocalization.mk' R_55 (s : ℤ) ⟨a, haS⟩)
    (IsLocalization.mk'_mul_mk'_eq_one' _ _ haS)

theorem R_55_ker_red6_le_jacobson : RingHom.ker R_55_red6 ≤ Ring.jacobson R_55 := by
  intro z hz
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro w
  refine R_55_isUnit_of_isUnit_red6 ?_
  rw [map_add, map_one, map_mul, RingHom.mem_ker.mp hz, mul_zero, add_zero]
  exact isUnit_one

/-- `PROP_000024` (semilocal) holds for `RING_000055`. -/
@[dart_ring_property]
theorem P_24_R_55 : P_24 R_55 :=
  SemilocalRefute.P_24_of_surjective R_55_red6 R_55_red6_surjective R_55_ker_red6_le_jacobson
    inferInstance

end

section

/-- **Idempotents do not lift modulo `J(R_55) = (6)`.**  This is DART's own reason for
`RING_000055 × PROP_000025` ("lacks"): `R_55 ⧸ J(R_55) ≅ ℤ/6` has four idempotents, while `R_55`
is a domain and so has only `0` and `1`.

Concretely, `3` is idempotent modulo `J` (`3·3 − 3 = 6 ∈ J`), but neither `3 − 0 = 3` nor
`3 − 1 = 2` lies in `J`. -/
theorem not_liftRad_R_55 : ¬ P25.LiftRad R_55 := by
  rw [P25.liftRad_iff]
  intro h
  have hsq : algebraMap ℤ R_55 (3 : ℤ) * algebraMap ℤ R_55 (3 : ℤ) - algebraMap ℤ R_55 (3 : ℤ)
      ∈ Ring.jacobson R_55 := by
    have : algebraMap ℤ R_55 (3 : ℤ) * algebraMap ℤ R_55 (3 : ℤ) - algebraMap ℤ R_55 (3 : ℤ)
        = algebraMap ℤ R_55 (6 : ℤ) := by
      rw [← map_mul, ← map_sub]
      norm_num
    rw [this]
    exact six_mem_jacobson_R_55
  obtain ⟨e, he, hem⟩ := h _ hsq
  have he' : IsIdempotentElem e := he
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he' with rfl | rfl
  · refine three_notMem_jacobson_R_55 ?_
    have : algebraMap ℤ R_55 (3 : ℤ) = -(0 - algebraMap ℤ R_55 (3 : ℤ)) := by ring
    rw [this]
    exact Submodule.neg_mem _ hem
  · refine two_notMem_jacobson_R_55 ?_
    have : algebraMap ℤ R_55 (2 : ℤ) = -(1 - algebraMap ℤ R_55 (3 : ℤ)) := by
      rw [show (3 : ℤ) = 1 + 2 by norm_num, map_add, map_one]
      ring
    rw [this]
    exact Submodule.neg_mem _ hem

/-- DART records `RING_000055 × PROP_000025` ("semiperfect") as **lacks**. -/
@[dart_ring_property]
theorem not_P_25_R_55 : ¬ P_25 R_55 := fun h => not_liftRad_R_55 h.2

end

section

/-- `ℤ_S`, `S = ((2) ∪ (3))ᶜ`, is excellent: DART's reason is "localization of an excellent ring
(the integers)".  `ℤ` is excellent (Stacks 07QS) and each conjunct passes to localizations. -/
@[dart_ring_property]
theorem P_136_R_55 : P_136 R_55 :=
  P_136_of_isLocalization ℤ isGrothendieckRing_int isJ2_int S_55 R_55

end

section

/-- DART records `RING_000055 × PROP_000145` as **has**: "semilocal Noetherian domain with
dimension 1".  Formalized through the cheaper criterion of `GoldmanDimension.lean`: `R_55` is a
PID (hence `Ring.DimensionLEOne`) and `6 ≠ 0` lies in its Jacobson radical, so every nonzero
`b` has `b ∣ 6ⁿ` for some `n` and `Frac R_55 = R_55[1/6]`.  No Noetherian hypothesis is used. -/
@[dart_ring_property]
theorem P_145_R_55 : P_145 R_55 := by
  refine P_145_of_dimensionLEOne_of_mem_jacobson (algebraMap ℤ R_55 (6 : ℤ)) ?_
    six_mem_jacobson_R_55
  intro h
  have : (6 : ℤ) = 0 := R_55_algebraMap_injective (by simpa using h)
  norm_num at this

end

end DartLean
