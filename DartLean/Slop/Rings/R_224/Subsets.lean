module

public import DartLean.Slop.Rings.R_224.P_94
public import DartLean.Slop.Rings.R_125.Subsets
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Socle.SubsetsOpposite
public import Mathlib.Algebra.GroupWithZero.Idempotent

@[expose] public section

/-! # Subsets of the restricted product over the second Weyl algebra -/

namespace DartLean

open Filter R_224

/-- A sequence is a unit if every coordinate is nonzero and all but finitely many
coordinates are images of nonzero rational scalars. -/
theorem R_224_mem_units_iff (x : R_224) :
    x ∈ units R_224 ↔
      (∀ i, eval i x ≠ 0) ∧
      ∀ᶠ i in cofinite, ∃ c : ℚ, c ≠ 0 ∧ eval i x = R_125.toFrac (algebraMap ℚ R_125 c) := by
  change IsUnit x ↔ _
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun i => (u.isUnit.map (eval i)).ne_zero, ?_⟩
    filter_upwards [(u : R_224).property, (↑u⁻¹ : R_224).property] with i hi hi'
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hi'
    change R_125.toFrac a = eval i (u : R_224) at ha
    change R_125.toFrac b = eval i (↑u⁻¹ : R_224) at hb
    have hab := congrArg (eval i) u.mul_inv
    rw [map_mul, map_one, ← ha, ← hb, ← map_mul, ← map_one R_125.toFrac] at hab
    have hunit : a ∈ units R_125 := IsUnit.of_mul_eq_one b (R_125.toFrac_injective hab)
    rw [R_125_units_eq] at hunit
    obtain ⟨c, hc, rfl⟩ := hunit
    exact ⟨c, hc, ha.symm⟩
  · rintro ⟨hnz, hscalar⟩
    let scalar := R_125.toFrac.comp (algebraMap ℚ R_125)
    let y : R_224 := RestrictedProduct.mk (fun i => (eval i x)⁻¹) (hscalar.mono fun i hi => by
      obtain ⟨c, _, hc⟩ := hi
      refine ⟨algebraMap ℚ R_125 c⁻¹, ?_⟩
      change scalar c⁻¹ = (eval i x)⁻¹
      exact (map_inv₀ scalar c).trans (congrArg Inv.inv hc.symm))
    refine ⟨⟨x, y, R_224.ext fun i => ?_, R_224.ext fun i => ?_⟩, rfl⟩
    · rw [map_mul, map_one]
      exact mul_inv_cancel₀ (hnz i)
    · rw [map_mul, map_one]
      exact inv_mul_cancel₀ (hnz i)

/-- The unit set of the restricted product, given by its coordinate criterion. -/
@[dart_ring_fact]
theorem R_224_units_eq :
    units R_224 = {x | (∀ i, eval i x ≠ 0) ∧
      ∀ᶠ i in cofinite, ∃ c : ℚ, c ≠ 0 ∧ eval i x = R_125.toFrac (algebraMap ℚ R_125 c)} :=
  Set.ext R_224_mem_units_iff

/-- The idempotents are the sequences with each coordinate equal to zero or one. -/
@[dart_ring_fact]
theorem R_224_idempotents_eq :
    idempotents R_224 = {x | ∀ i, eval i x = 0 ∨ eval i x = 1} := by
  ext x
  change IsIdempotentElem x ↔ _
  refine ⟨fun h i => (h.map (eval i)).eq_zero_or_one, fun h => ?_⟩
  exact R_224.ext fun i => (map_mul (eval i) x x).trans
    (IsIdempotentElem.iff_eq_zero_or_one.mpr (h i)).eq

/-- The zero divisors are the sequences with at least one zero coordinate. -/
@[dart_ring_fact]
theorem R_224_zeroDivisors_eq :
    zeroDivisors R_224 = {x | ∃ i, eval i x = 0} := by
  ext x
  change x ∉ nonZeroDivisors R_224 ↔ _
  rw [mem_nonZeroDivisors_iff_eval_ne_zero]
  push Not
  rfl

/-- The left socle consists of the sequences with finite support. -/
@[dart_ring_fact]
theorem R_224_socle_eq :
    (Ring.socle R_224 : Set R_224) = {x | {i | eval i x ≠ 0}.Finite} := by
  classical
  let I : Ideal R_224 := PiSocle.finsuppIdeal.comap (RingHom.pi eval)
  change (Ring.socle R_224 : Set R_224) = (I : Set R_224)
  refine congrArg SetLike.coe (le_antisymm ?_ ?_)
  · rw [socle_eq_sSup_atoms]
    refine sSup_le fun J hJ => ?_
    obtain ⟨x, hxJ, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ.1
    obtain ⟨i, y, hy⟩ := exists_mul_eq_single_one hx
    have hsingle : single i 1 ∈ J := hy ▸ J.mul_mem_left y hxJ
    have hne : single i 1 ≠ 0 := fun h =>
      one_ne_zero (α := R_125.Frac) (by simpa using congrArg (eval i) h)
    have hspan : Ideal.span {single i 1} = J :=
      (hJ.le_iff.mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hsingle))).resolve_left
        (by simpa using hne)
    rw [← hspan, Ideal.span_le, Set.singleton_subset_iff]
    change {j | eval j (single i 1) ≠ 0}.Finite
    exact (Set.finite_singleton i).subset fun j hj => by
      rw [Set.mem_singleton_iff]
      by_contra hji
      exact hj (by simp [hji])
  · intro x hx
    have hfin : {i | eval i x ≠ 0}.Finite := hx
    have hsum : ∑ i ∈ hfin.toFinset, single i (eval i x) = x := by
      apply R_224.ext
      intro j
      simp only [map_sum, eval_single]
      by_cases hj : j ∈ hfin.toFinset
      · rw [Finset.sum_eq_single_of_mem j hj]
        · simp
        · intro i _ hij
          simp [Ne.symm hij]
      · have hz : eval j x = 0 := by
          by_contra hnz
          exact hj (hfin.mem_toFinset.mpr hnz)
        rw [hz]
        exact Finset.sum_eq_zero fun i hi => ite_eq_right (show j ≠ i from fun h =>
          hj (h.symm ▸ hi))
    rw [← hsum]
    refine Ideal.sum_mem _ fun i _ => ?_
    have he : x * single i 1 = single i (eval i x) := by
      apply R_224.ext
      intro j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    exact he ▸ (Ring.socle R_224).mul_mem_left x (single_one_mem_socle i)

/-- The right socle also consists of the sequences with finite support. -/
@[dart_ring_fact]
theorem R_224_socle_op_eq :
    (Ring.socle R_224ᵐᵒᵖ : Set R_224ᵐᵒᵖ) = {x | {i | eval i x.unop ≠ 0}.Finite} := by
  ext z
  obtain ⟨x, rfl⟩ := R_224.opEquiv.surjective z
  change R_224.opEquiv x ∈ Ring.socle R_224ᵐᵒᵖ ↔
    {i | eval i (R_224.opEquiv x).unop ≠ 0}.Finite
  rw [mem_socle_congr R_224.opEquiv, RingEquiv.symm_apply_apply]
  change x ∈ (Ring.socle R_224 : Set R_224) ↔ _
  rw [R_224_socle_eq]
  let _ : StarRing R_125 := Classical.choice P_163_R_125
  let _ : StarRing R_125.Frac := GoldieQuotient.fractionStarRing
  change {i | eval i x ≠ 0}.Finite ↔ {i | star (eval i x) ≠ 0}.Finite
  have hsupport : {i | eval i x ≠ 0} = {i | star (eval i x) ≠ 0} :=
    Set.ext fun _ => not_congr star_eq_zero.symm
  rw [hsupport]

end DartLean
