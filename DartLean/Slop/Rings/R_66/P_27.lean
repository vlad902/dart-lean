module

public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Rings.R_66.P_70

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000066` (the first Weyl algebra) does not have stable range 1 (`PROP_000027`)

The `x`-order (the number of `ad y` steps needed to kill an element) is additive
(`R_66.exists_ad_mul_ne_zero`), and the elements of order `0` are exactly the polynomials in `y`
(`R_66.exists_Ymap_of_ady_eq_zero`).  Hence:

* if a product `a b` (with `b ≠ 0`) lies in `ℚ[y]`, so does `a`;
* the units of `A₁(ℚ)` lie in `ℚ[y]`, and are units there, i.e. nonzero constants.

The commuting unimodular relation `(1 − y)(1 + y) + y² = 1` then refutes stable range 1 exactly as
for `ℚ[y]` (`not_P_27_R_7`): if `(1 + y) + r y²` were a unit, it and hence `r` would lie in
`ℚ[y]`, and `1 + X + q X²` is never a constant (its `X`-coefficient is `1`).  This is the degree
lemma (DL), run with the `x`-order instead of the total degree. -/

namespace R_66

/-- If `a b ∈ ℚ[y]` (i.e. `ad y` kills it) and `b ≠ 0`, then `ad y` kills `a`. -/
theorem ady_eq_zero_of_mul {a b : R_66} (hb : b ≠ 0) (h : adAlg ℚ y (a * b) = 0) :
    adAlg ℚ y a = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  obtain ⟨m, n, ham, -, hne⟩ := exists_ad_mul_ne_zero ha hb
  rcases Nat.eq_zero_or_pos (m + n) with hmn | hmn
  · have hm : m = 0 := by omega
    subst hm
    simpa using ham
  · exfalso
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    refine hne ?_
    rw [show m + n = k + 1 by omega, adAlg_pow_succ_apply, h, map_zero]

/-- A unit of `A₁(ℚ)` is `Ymap` of a unit of `ℚ[y]`. -/
theorem exists_isUnit_of_isUnit {u : R_66} (hu : IsUnit u) :
    ∃ p : ℚ[X], IsUnit p ∧ u = Ymap p := by
  obtain ⟨w, rfl⟩ := hu
  set v : R_66 := ↑w⁻¹
  have hv : (w : R_66) * v = 1 := w.mul_inv
  have hv0 : v ≠ 0 := w⁻¹.ne_zero
  have hu0 : (w : R_66) ≠ 0 := w.ne_zero
  have h1 : adAlg ℚ y (↑w * v) = 0 := by rw [hv]; simp
  have h2 : adAlg ℚ y (v * ↑w) = 0 := by rw [show v * ↑w = 1 from w.inv_mul]; simp
  obtain ⟨p, hp⟩ := exists_Ymap_of_ady_eq_zero (ady_eq_zero_of_mul hv0 h1)
  obtain ⟨q, hq⟩ := exists_Ymap_of_ady_eq_zero (ady_eq_zero_of_mul hu0 h2)
  refine ⟨p, IsUnit.of_mul_eq_one q (Ymap_injective ?_), hp⟩
  rw [map_mul, ← hp, ← hq, hv, map_one]

end R_66

open R_66 in
/-- **`RING_000066` lacks stable range 1** (`PROP_000027`). -/
@[dart_ring_property]
theorem not_P_27_R_66 : ¬ P_27 R_66 := by
  have key : ∀ r : R_66, ¬ IsUnit (Ymap (1 + X) + r * Ymap (X ^ 2)) := by
    intro r hu
    obtain ⟨p, hp, hpu⟩ := exists_isUnit_of_isUnit hu
    have hb : Ymap (X ^ 2 : ℚ[X]) ≠ 0 := Ymap_ne_zero (pow_ne_zero 2 X_ne_zero)
    have hr : adAlg ℚ y r = 0 := by
      refine ady_eq_zero_of_mul hb ?_
      rw [show r * Ymap (X ^ 2) = Ymap (p - (1 + X)) by rw [map_sub, ← hpu]; abel]
      exact ady_Ymap _
    obtain ⟨q, rfl⟩ := exists_Ymap_of_ady_eq_zero hr
    rw [← map_mul, ← map_add] at hpu
    have hq : (1 + X + q * X ^ 2 : ℚ[X]) = p := Ymap_injective hpu
    have hdeg : (1 + X + q * X ^ 2 : ℚ[X]).natDegree = 0 := by
      rw [hq]; exact natDegree_eq_zero_of_isUnit hp
    have hzero : (1 + X + q * X ^ 2 : ℚ[X]).coeff 1 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, coeff_one, coeff_X_one, coeff_mul_X_pow'] at hzero
    norm_num at hzero
  exact StableRangeRefute.not_isStableRange1_of_witness (R := R_66) (Ymap (1 + X)) (Ymap (X ^ 2))
    (Ymap (1 - X)) (by rw [← map_mul, ← map_add, ← map_one Ymap]; congr 1; ring) key

end DartLean
