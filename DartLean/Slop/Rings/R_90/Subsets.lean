module

public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Rings.R_90.Def
public import DartLean.Slop.Rings.R_90.P_157
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

open MvPolynomial
open scoped nonZeroDivisors

namespace DartLean

/-! # DART's `SUBSET_000007` (right socle) for `RING_000090` = `ℚ[x, y]/(x², xy)`

`Def.lean` computes the left socle (`R_90_socle_eq : socle R_90 = (x)`), which is DART's
`SUBSET_000008`.  DART records the same value `(x)` for the **right** socle, and since `R_90` is
commutative that is the image of `(x)` under `op : R_90 → R_90ᵐᵒᵖ`
(`socle_op_eq_span_op`, `DartLean/Slop/Socle/SubsetsOpposite.lean`). -/

/-- The only idempotents are `0` and `1`: an idempotent maps to an idempotent of the domain
`ℚ[y]`, hence to `0` or `1`, and the kernel of `toPoly_90` is square-zero. -/
@[dart_ring_fact]
theorem R_90_idempotents_eq : idempotents R_90 = {0, 1} := by
  ext a
  simp only [idempotents, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ha'
    have ha : IsIdempotentElem a := ha'
    have hp : IsIdempotentElem (toPoly_90 a) := by
      change toPoly_90 a * toPoly_90 a = toPoly_90 a
      rw [← map_mul, ha]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hp with h | h
    · left
      rw [← ha]
      exact mul_self_eq_zero_of_toPoly_eq_zero h
    · right
      have h1 : toPoly_90 (1 - a) = 0 := by rw [map_sub, map_one, h, sub_self]
      have h2 : (1 - a) * (1 - a) = 0 := mul_self_eq_zero_of_toPoly_eq_zero h1
      have h3 : IsIdempotentElem (1 - a) := ha.one_sub
      have h4 : (1 : R_90) - a = 0 := by rw [← h3, h2]
      exact (sub_eq_zero.mp h4).symm
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- **The socle of `ℚ[x, y]/(x², xy)` is `(x)`**, matching DART's `SUBSET_000007`/`SUBSET_000008`
for `RING_000090`. -/
@[dart_ring_fact]
theorem R_90_socle_eq : Ring.socle R_90 = Ideal.span {x_90} := by
  rw [socle_eq_sSup_atoms]
  exact le_antisymm (sSup_le fun p hp ↦ isAtom_le_span_x_90 hp) (le_sSup isAtom_span_x_90)

/-- **Nilpotents** of `ℚ[x,y]/(x², xy)`: the kernel of `x ↦ 0, y ↦ y` onto `ℚ[y]` (the ideal
`ℚ·x`). -/
@[dart_ring_fact]
theorem R_90_nilpotents_eq : nilpotents R_90 = (RingHom.ker toPoly_90 : Set R_90) := by
  ext a
  simp only [nilpotents, Set.mem_ofPred_eq, SetLike.mem_coe, RingHom.mem_ker]
  constructor
  · rintro ⟨n, hn⟩
    have : toPoly_90 a ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact pow_eq_zero_iff'.mp this |>.1
  · intro h
    exact ⟨2, by rw [pow_two]; exact mul_self_eq_zero_of_toPoly_eq_zero h⟩

/-- An element of `ker toPoly_90` is `x * g`. -/
theorem R_90_exists_eq_x_mul {a : R_90} (h : toPoly_90 a = 0) : ∃ g : R_90, a = x_90 * g := by
  obtain ⟨f, rfl⟩ := π_90_surjective a
  rw [toPoly_90_π] at h
  obtain ⟨g, rfl⟩ := X_zero_dvd_of_evalXZero_eq_zero h
  exact ⟨π_90 g, by rw [x_90, ← map_mul]⟩

theorem R_90_ker_mul_ker {a b : R_90} (ha : toPoly_90 a = 0) (hb : toPoly_90 b = 0) :
    a * b = 0 := by
  obtain ⟨g, rfl⟩ := R_90_exists_eq_x_mul ha
  obtain ⟨h, rfl⟩ := R_90_exists_eq_x_mul hb
  calc x_90 * g * (x_90 * h) = (x_90 * x_90) * (g * h) := by ring
    _ = 0 := by rw [x_90_sq, zero_mul]

/-- **`SUB_6`**: the singular ideal of `ℚ[x, y]/(x², xy)` is `(x) = ker toPoly_90`. -/
@[dart_ring_fact]
theorem R_90_singularIdeal_eq :
    (singularIdeal R_90 : Set R_90) = (RingHom.ker toPoly_90 : Set R_90) := by
  ext z
  rw [SetLike.mem_coe, mem_singularIdeal_iff_forall, SetLike.mem_coe, RingHom.mem_ker]
  constructor
  · intro h
    by_contra hz
    have hy : y_90 ≠ 0 := by
      intro h0
      have := congrArg toPoly_90 h0
      rw [toPoly_90_y_90, map_zero] at this
      exact Polynomial.X_ne_zero this
    obtain ⟨r, hr, hr0⟩ := h y_90 hy
    have h1 : toPoly_90 r * Polynomial.X * toPoly_90 z = 0 := by
      rw [← toPoly_90_y_90, ← map_mul, ← map_mul, hr0, map_zero]
    have h2 : toPoly_90 r = 0 := by
      rcases mul_eq_zero.mp h1 with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact h4
        · exact absurd h4 Polynomial.X_ne_zero
      · exact absurd h3 hz
    obtain ⟨g, hg⟩ := R_90_exists_eq_x_mul h2
    apply hr
    rw [hg]
    calc x_90 * g * y_90 = (x_90 * y_90) * g := by ring
      _ = 0 := by rw [x_90_mul_y_90, zero_mul]
  · intro hz f hf
    by_cases hf0 : toPoly_90 f = 0
    · refine ⟨1, by simpa using hf, ?_⟩
      rw [one_mul, R_90_ker_mul_ker hf0 hz]
    · refine ⟨y_90, ?_, ?_⟩
      · intro h0
        have := congrArg toPoly_90 h0
        rw [map_mul, toPoly_90_y_90, map_zero] at this
        rcases mul_eq_zero.mp this with h | h
        · exact Polynomial.X_ne_zero h
        · exact hf0 h
      · obtain ⟨g, rfl⟩ := R_90_exists_eq_x_mul hz
        calc y_90 * f * (x_90 * g) = (x_90 * y_90) * (f * g) := by ring
          _ = 0 := by rw [x_90_mul_y_90, zero_mul]

/-- An element of `ℚ[x, y]/(x², xy)` is a unit iff its image in `ℚ[y]` (setting `x = 0`) is a
nonzero constant. -/
theorem R_90_mem_units_iff (r : R_90) :
    r ∈ units R_90 ↔ ∃ c : ℚ, c ≠ 0 ∧ toPoly_90 r = Polynomial.C c := by
  constructor
  · intro h
    obtain ⟨c, hc, hcr⟩ := Polynomial.isUnit_iff.mp (h.map toPoly_90)
    exact ⟨c, hc.ne_zero, hcr.symm⟩
  · rintro ⟨c, hc, h⟩
    refine R_90.isUnit_of_isUnit_toPoly ?_
    rw [h]
    exact (IsUnit.mk0 c hc).map Polynomial.C

/-- `units R_90` as a set (`R_90_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_90_units_eq :
    (units R_90 : Set R_90) = {r : R_90 | ∃ c : ℚ, c ≠ 0 ∧ toPoly_90 r = Polynomial.C c} :=
  Set.ext fun y => R_90_mem_units_iff (r := y)

/-- **Zero divisors** of `ℚ[x, y]/(x², xy)`: the ideal `(x, y)` of elements vanishing at the
origin (`(x, y) = ann(x)` is an embedded associated prime). -/
theorem R_90_mem_zeroDivisors_iff (r : R_90) : r ∈ zeroDivisors R_90 ↔ ev0_90 r = 0 := by
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨g, hg, hgr⟩
    by_contra hr
    have hpr : toPoly_90 r ≠ 0 := fun h => hr (ev0_90_eq_zero_of_toPoly_eq_zero h)
    have hpg : toPoly_90 g = 0 := by
      have := congrArg toPoly_90 hgr
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hpr
    obtain ⟨h, rfl⟩ := R_90_exists_eq_x_mul hpg
    have hu : IsUnit (π_90 (C (ev0_90 r))) := ((IsUnit.mk0 _ hr).map C).map π_90
    apply hg
    have e1 : x_90 * h * r = (x_90 * h) * π_90 (C (ev0_90 r)) := by
      rw [mul_assoc, mul_assoc, mul_comm h r, ← mul_assoc x_90 r, mul_comm x_90 r, mul_x_90]
      ring
    rw [hgr] at e1
    exact (hu.mul_left_eq_zero).mp e1.symm
  · intro hr
    refine ⟨x_90, x_90_ne_zero, ?_⟩
    rw [mul_comm, mul_x_90, hr, map_zero, map_zero, zero_mul]

/-- `zeroDivisors R_90` as a set (`R_90_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_90_zeroDivisors_eq :
    (zeroDivisors R_90 : Set R_90) = {r : R_90 | ev0_90 r = 0} :=
  Set.ext fun y => R_90_mem_zeroDivisors_iff (r := y)

end DartLean
