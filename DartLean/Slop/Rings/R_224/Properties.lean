module

public import DartLean.Slop.Rings.R_224.Def
public import DartLean.Slop.Rings.R_125.P_27
public import DartLean.Slop.Rings.R_125.P_71
public import DartLean.Slop.Localization.FractionStar
public import DartLean.Slop.Modules.RestrictedProduct
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_96.Def

@[expose] public section

/-! # Ring properties of the restricted product over the second Weyl algebra -/

namespace DartLean

namespace R_224

/-- The diagonal map from the second Weyl algebra. -/
noncomputable def const : R_125 →+* R_224 :=
  restrictedProductConst.comp coefficientEquiv.toRingHom

/-- The involution on the fraction division ring acts coordinatewise. -/
@[instance_reducible]
noncomputable def pointwiseStar (s : StarRing R_125) : StarRing R_224 := by
  letI := s
  let t : StarRing R_125.Frac := GoldieQuotient.fractionStarRing
  let star' : R_224 → R_224 := fun x =>
    RestrictedProduct.mk (fun i => t.star (eval i x))
      (x.property.mono fun i hi => by
        obtain ⟨a, ha⟩ := hi
        change R_125.toFrac a = eval i x at ha
        exact ⟨star a, by
          change R_125.toFrac (star a) = t.star (eval i x)
          rw [← ha]
          exact (GoldieQuotient.fractionStarRing_ι a).symm⟩)
  letI : Star R_125.Frac := ⟨t.star⟩
  letI : Star R_224 := ⟨star'⟩
  exact {
    star_involutive := fun x => ext fun i => t.star_involutive (eval i x)
    star_mul := fun x y => ext fun i => t.star_mul (eval i x) (eval i y)
    star_add := fun x y => ext fun i => t.star_add (eval i x) (eval i y) }

/-- The restricted product is isomorphic to its opposite via its coordinatewise involution. -/
noncomputable def opEquiv : R_224 ≃+* R_224ᵐᵒᵖ := by
  letI := pointwiseStar (Classical.choice P_163_R_125)
  exact starRingEquiv

private theorem single_one_ne_zero (i : ℕ) : single i 1 ≠ 0 := by
  intro h
  have := congrArg (eval i) h
  simp at this

/-- A nonzero sequence has a left multiple equal to a singleton coordinate idempotent. -/
theorem exists_mul_eq_single_one {x : R_224} (hx : x ≠ 0) :
    ∃ i : ℕ, ∃ y : R_224, y * x = single i 1 := by
  have h : ∃ i : ℕ, eval i x ≠ 0 := by
    by_contra! h
    exact hx (ext fun i => (h i).trans (map_zero _).symm)
  obtain ⟨i, hi⟩ := h
  refine ⟨i, single i (eval i x)⁻¹, ext fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    simp [inv_mul_cancel₀ hi]
  · simp [hj]

private theorem isAtom_span_single_one (i : ℕ) :
    IsAtom (Ideal.span {single i 1} : Ideal R_224) := by
  constructor
  · intro h
    exact single_one_ne_zero i ((Submodule.eq_bot_iff _).mp h _ (Ideal.subset_span rfl))
  · intro I hI
    by_contra hI0
    obtain ⟨x, hxI, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (le_of_lt hI hxI)
    obtain ⟨j, y, hy⟩ := exists_mul_eq_single_one hx
    have hij : j = i := by
      by_contra hji
      have hh := congrArg (eval j) hr
      have hzero : eval j x = 0 := by simpa [hji] using hh.symm
      have := congrArg (eval j) hy
      simp [hzero] at this
    subst j
    have hg : single i 1 ∈ I := hy ▸ I.mul_mem_left y hxI
    exact not_le_of_gt hI (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg))

/-- The singleton coordinate idempotents belong to the left socle. -/
theorem single_one_mem_socle (i : ℕ) : single i 1 ∈ Ring.socle R_224 := by
  have h : (Ideal.span {single i 1} : Ideal R_224) ≤ Ring.socle R_224 := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup (isAtom_span_single_one i)
  exact h (Ideal.subset_span rfl)

private noncomputable def x₂ : R_125 := DiffPoly.C R_125.derivative Polynomial.X

private theorem commutator : R_125.z * x₂ = x₂ * R_125.z + 1 := by
  exact (DiffPoly.X_mul_C (d := R_125.derivative) Polynomial.X).trans (by
    change _ + DiffPoly.C R_125.derivative (Polynomial.derivative Polynomial.X) = _
    rw [Polynomial.derivative_X, map_one]
    rfl)

private theorem not_mul_z_eq_one (r : R_125) : r * R_125.z ≠ 1 := by
  intro hr
  let r' : DiffPoly R_125.derivative := r
  have h0 : DiffPoly.coeff R_125.derivative (r' * DiffPoly.X R_125.derivative) 0 =
      DiffPoly.coeff R_125.derivative 1 0 :=
    congrArg (fun x : R_125 => DiffPoly.coeff R_125.derivative x 0) hr
  rw [DiffPoly.coeff_mul_X_zero, DiffPoly.coeff_one_zero] at h0
  exact zero_ne_one h0

private theorem not_leftDuo_coeff : ¬ P_84.left R_125 := by
  intro h
  let I : Ideal R_125 := Ideal.span {R_125.z}
  have hz : R_125.z ∈ I := Ideal.subset_span rfl
  have hm := (h I).mul_mem_of_left x₂ hz
  have hone : (1 : R_125) ∈ I := by
    have he := I.sub_mem hm (I.mul_mem_left x₂ hz)
    rwa [commutator, add_sub_cancel_left] at he
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hone
  exact not_mul_z_eq_one r hr

private theorem span_const_z_ne_top : (Ideal.span {const R_125.z} : Ideal R_224) ≠ ⊤ := by
  intro h
  have hm : (1 : R_224) ∈ Ideal.span {const R_125.z} := by rw [h]; trivial
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hm
  obtain ⟨i, a, ha⟩ := r.property.exists
  change R_125.toFrac a = eval i r at ha
  have he := congrArg (eval i) hr
  rw [map_mul, map_one, ← ha] at he
  change R_125.toFrac a * R_125.toFrac R_125.z = 1 at he
  rw [← map_mul, ← map_one R_125.toFrac] at he
  exact not_mul_z_eq_one a (R_125.toFrac_injective he)

end R_224

open R_224 in
/-- The restricted product is reduced since each coordinate ring is a division ring. -/
@[dart_ring_property]
theorem P_10_R_224 : P_10 R_224 := by
  let f : R_224 →*₀ (ℕ → R_125.Frac) :=
    { toFun := fun x i => eval i x
      map_one' := funext fun _ => map_one _
      map_zero' := funext fun _ => map_zero _
      map_mul' := fun x y => funext fun _ => map_mul _ x y }
  exact isReduced_of_injective f fun _ _ h => ext fun i => congrFun h i

open R_224 in
/-- Each nonzero left ideal meets the socle in a singleton coordinate idempotent. -/
@[dart_ring_property]
theorem P_101_left_R_224 : P_101.left R_224 := by
  intro I hI
  obtain ⟨x, hxI, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨i, y, hy⟩ := exists_mul_eq_single_one hx
  intro h
  have hmem : single i 1 ∈ Ring.socle R_224 ⊓ I :=
    ⟨single_one_mem_socle i, hy ▸ I.smul_mem y hxI⟩
  exact single_one_ne_zero i ((Submodule.eq_bot_iff _).mp h _ hmem)

/-- The Weyl involution extends to the restricted product. -/
@[dart_ring_property]
theorem P_163_R_224 : P_163 R_224 :=
  ⟨R_224.pointwiseStar (Classical.choice P_163_R_125)⟩

open R_224 in
/-- Stable range one would descend to the second Weyl algebra. -/
@[dart_ring_property]
theorem not_P_27_R_224 : ¬ P_27 R_224 := fun h =>
  not_P_27_R_125 (P_27.well_defined coefficientEquiv.symm (P_27_of_restrictedProduct h))

open R_224 in
/-- Left duo would descend to the second Weyl algebra. -/
@[dart_ring_property]
theorem not_P_84_left_R_224 : ¬ P_84.left R_224 := fun h =>
  not_leftDuo_coeff
    (P_84.well_defined coefficientEquiv.symm (P_84_left_of_restrictedProduct h))

open R_224 in
/-- A maximal left ideal containing the constant derivative cannot be two-sided. -/
@[dart_ring_property]
theorem not_P_96_left_R_224 : ¬ P_96.left R_224 := by
  intro h
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ span_const_z_ne_top
  have hz : const R_125.z ∈ I := hle (Ideal.subset_span rfl)
  have he := I.sub_mem (h I hI _ hz (const x₂)) (I.mul_mem_left (const x₂) hz)
  simp only [← map_mul, R_224.commutator, map_add, map_one, add_sub_cancel_left] at he
  exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ he isUnit_one)

open R_224 in
/-- Semiheredity would descend to the second Weyl algebra. -/
@[dart_ring_property]
theorem not_P_71_right_R_224 : ¬ P_71.right R_224 := by
  intro h
  have hl := P_71.well_defined opEquiv.symm h
  have hcoeff : P_71.left coefficientRing := isLeftSemihereditaryRing_of_restrictedProduct hl
  obtain ⟨star⟩ := P_163_R_125
  let := star
  exact not_P_71_right_R_125 (P_71.well_defined (starRingEquiv (R := R_125))
    (P_71.well_defined coefficientEquiv.symm hcoeff))

end DartLean
