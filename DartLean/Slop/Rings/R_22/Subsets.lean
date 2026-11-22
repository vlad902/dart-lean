module

public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_22.P_21
public import DartLean.Slop.Rings.R_22.Coords
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

namespace DartLean

namespace R_22

/-! # DART's recorded subset of `RING_000022` (`ℤ⟨x, y⟩/(y², yx)`)

DART records `SUBSET_000001` (Jacobson radical) `= (y)`.

Both inclusions are already in place:

* `J(R_22) ≤ ker π`, because `π : R_22 ↠ ℤ[x]` is surjective and `J(ℤ[X]) = 0` by Amitsur
  (`R_22_jacobson_polynomial_int_eq_bot`); this is `R_22_pi_eq_zero_of_mem_jacobson`.
* `ker π ≤ J(R_22)`, because `ker π = ℤ[x]·y` **squares to zero** (`mul_eq_zero_of_pi_eq_zero`),
  so every element of it is nilpotent and `DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent` applies.

Finally `ker π = R·y = (y)` — the normal form `p(x) + q(x)·y` gives
`eq_evalx_mul_y_of_pi_eq_zero`. -/

/-- `ker π` is exactly the principal left ideal `(y)`. -/
theorem ker_pi_eq_span_y : RingHom.ker pi = Ideal.span ({y} : Set R_22) := by
  refine le_antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨q, rfl⟩ := eq_evalx_mul_y_of_pi_eq_zero (RingHom.mem_ker.mp hz)
    exact Ideal.mem_span_singleton'.mpr ⟨evalx q, rfl⟩
  · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [RingHom.mem_ker, map_mul, pi_y, mul_zero]

/-- **DART's `SUBSET_000001` for `RING_000022`**: `J(R_22) = (y)`. -/
@[dart_ring_fact]
theorem R_22_jacobson_eq : Ring.jacobson R_22 = Ideal.span ({y} : Set R_22) := by
  rw [← ker_pi_eq_span_y]
  refine le_antisymm (fun z hz => RingHom.mem_ker.mpr (R_22_pi_eq_zero_of_mem_jacobson hz)) ?_
  refine DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent fun z hz => ⟨2, ?_⟩
  rw [pow_two]
  exact mul_eq_zero_of_pi_eq_zero (RingHom.mem_ker.mp hz) (RingHom.mem_ker.mp hz)

end R_22

/-- The units of `ℤ⟨x, y⟩/(y², yx)` are the elements with image `±1` in `ℤ[x]` (killing `y`). -/
theorem R_22_mem_units_iff (z : R_22) : z ∈ units R_22 ↔ R_22.pi z = 1 ∨ R_22.pi z = -1 := by
  change IsUnit z ↔ _
  rw [isUnit_iff_isUnit_map_of_ker_le_jacobson R_22.pi R_22.pi_surjective (fun x hx => by
    rw [R_22.R_22_jacobson_eq, ← R_22.ker_pi_eq_span_y]; exact hx), Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    rcases Int.isUnit_iff.mp hr with rfl | rfl
    · exact Or.inl (by rw [← h, map_one])
    · exact Or.inr (by rw [← h, map_neg, map_one])
  · rintro (h | h)
    · exact ⟨1, isUnit_one, by rw [h, map_one]⟩
    · exact ⟨-1, isUnit_one.neg, by rw [h, map_neg, map_one]⟩

/-- `units R_22` as a set (`R_22_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_22_units_eq :
    (units R_22 : Set R_22) = {z : R_22 | R_22.pi z = 1 ∨ R_22.pi z = -1} :=
  Set.ext fun y => R_22_mem_units_iff (z := y)

namespace R_22

open Polynomial

/-- **`SUB_9` for `RING_000022`**: `z = p(x) + q(x)y` is a zero divisor iff `p(0) = 0`, i.e. iff
its augmentation vanishes.  If `p(0) = 0` then `y · z = p(0) y = 0`; if `p(0) ≠ 0` then
`z · nf p' q' = nf (p p') (p q' + p'(0) q)` and `nf p' q' · z = nf (p' p) (p' q + p(0) q')`
both vanish only for `p' = q' = 0`. -/
theorem R_22_mem_zeroDivisors_iff (z : R_22) : z ∈ zeroDivisors R_22 ↔ eps z = 0 := by
  obtain ⟨p, q, rfl⟩ := exists_nf z
  rw [eps_nf]
  constructor
  · intro hz
    by_contra h0
    have hp : p ≠ 0 := fun hp => h0 (by rw [hp, coeff_zero])
    apply hz
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨p', q', rfl⟩ := exists_nf w
      rw [nf_mul, nf_eq_zero_iff] at hw
      have hp' : p' = 0 := (mul_eq_zero.mp hw.1).resolve_left hp
      subst hp'
      simp only [coeff_zero, map_zero, zero_mul, add_zero] at hw
      rw [(mul_eq_zero.mp hw.2).resolve_left hp, nf_zero]
    · obtain ⟨p', q', rfl⟩ := exists_nf w
      rw [nf_mul, nf_eq_zero_iff] at hw
      have hp' : p' = 0 := (mul_eq_zero.mp hw.1).resolve_right hp
      subst hp'
      simp only [zero_mul, zero_add] at hw
      rw [(mul_eq_zero.mp hw.2).resolve_left (C_ne_zero.mpr h0), nf_zero]
  · intro h0 hz
    have h := (mem_nonZeroDivisors_iff.mp hz).2 y
    rw [y_eq_nf, nf_mul, h0] at h
    have := h (by simp)
    rw [nf_eq_zero_iff] at this
    exact one_ne_zero this.2

/-- `zeroDivisors R_22` as a set (`R_22_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_22_zeroDivisors_eq :
    (zeroDivisors R_22 : Set R_22) = {z : R_22 | eps z = 0} :=
  Set.ext fun y => R_22_mem_zeroDivisors_iff (z := y)

/-- **`SUB_5` (right singular ideal) for `RING_000022`**: the right singular ideal is
`ker π = ℤ[x]·y = (y)`, although the left singular ideal is `0`.  For `z = q(x) y` the right
annihilator `{p' + q' y : p'(0) = 0}` is essential (a nonzero `p' + q' y` with `p' ≠ 0` has the
nonzero multiple `(p' + q' y) x = p' x` in it); for `z = p + q y` with `p ≠ 0` it is `0`. -/
theorem R_22_mem_singularIdeal_op_iff (z : R_22ᵐᵒᵖ) :
    z ∈ singularIdeal R_22ᵐᵒᵖ ↔ pi z.unop = 0 := by
  rw [mem_singularIdeal_iff_forall]
  obtain ⟨p, q, hz⟩ := exists_nf z.unop
  rw [hz, pi_nf]
  constructor
  · intro h
    obtain ⟨r, hr, h0⟩ := h 1 one_ne_zero
    rw [mul_one] at hr h0
    apply_fun MulOpposite.unop at h0
    rw [MulOpposite.unop_mul, MulOpposite.unop_zero, hz] at h0
    obtain ⟨p', q', hr'⟩ := exists_nf r.unop
    rw [hr', nf_mul, nf_eq_zero_iff] at h0
    by_contra hp
    have hp' : p' = 0 := (mul_eq_zero.mp h0.1).resolve_left hp
    subst hp'
    simp only [coeff_zero, map_zero, zero_mul, add_zero] at h0
    have hq' := (mul_eq_zero.mp h0.2).resolve_left hp
    subst hq'
    exact hr (MulOpposite.unop_injective (by rw [hr', nf_zero, MulOpposite.unop_zero]))
  · rintro rfl w hw
    obtain ⟨p', q', hw'⟩ := exists_nf w.unop
    by_cases hc : p'.coeff 0 = 0
    · refine ⟨1, by rwa [one_mul], ?_⟩
      apply MulOpposite.unop_injective
      rw [one_mul, MulOpposite.unop_mul, MulOpposite.unop_zero, hz, hw', nf_mul, hc]
      simp
    · have hp' : p' ≠ 0 := fun h => hc (by rw [h, coeff_zero])
      refine ⟨MulOpposite.op x, ?_, ?_⟩
      · intro h
        apply_fun MulOpposite.unop at h
        rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, hw', x_eq_nf,
          nf_mul, nf_eq_zero_iff] at h
        exact hp' ((mul_eq_zero.mp h.1).resolve_right X_ne_zero)
      · apply MulOpposite.unop_injective
        rw [MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
          MulOpposite.unop_zero, hz, hw', x_eq_nf, nf_mul, nf_mul]
        simp

/-- `singularIdeal R_22ᵐᵒᵖ` as a set (`R_22_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_22_singularIdeal_op_eq :
    (singularIdeal R_22ᵐᵒᵖ : Set R_22ᵐᵒᵖ) = {z : R_22ᵐᵒᵖ | pi z.unop = 0} :=
  Set.ext fun y => R_22_mem_singularIdeal_op_iff (z := y)

end R_22

end DartLean
