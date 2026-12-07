module

public import DartLean.Slop.Matrix.QuatMatrix
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

@[expose] public section

namespace DartLean.QuatMatrix

open MvPolynomial

/-! # The degree of the Hermitian form `z z̄ + w w̄` over `ℂ[xᵢ]`

The top homogeneous component of `z z̄ + w w̄` is `z_D z̄_D + w_D w̄_D` (`D = max(deg z, deg w)`),
which is nonzero by anisotropy (`aniso_poly`).  So if `z z̄ + w w̄` is a constant, `z` and `w` are
constants (`totalDegree_eq_zero_of_hermitian`).  Applied to a quaternionic `2 × 2` matrix, whose
determinant is exactly this form, it says: *a quaternionic polynomial matrix with constant
determinant is constant*. -/

variable {ι : Type*}

theorem degree_le_totalDegree_of_coeff_ne_zero {R : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} {d : ι →₀ ℕ} (h : p.coeff d ≠ 0) : d.degree ≤ p.totalDegree := by
  rw [Finsupp.degree_apply]
  exact le_totalDegree (mem_support_iff.mpr h)

theorem coeff_eq_zero_of_totalDegree_lt_degree {R : Type*} [CommSemiring R]
    {p : MvPolynomial ι R} {d : ι →₀ ℕ} (h : p.totalDegree < d.degree) : p.coeff d = 0 := by
  by_contra h'
  exact absurd (degree_le_totalDegree_of_coeff_ne_zero h') (not_le.mpr h)

/-- The degree-`2D` part of a product of two polynomials of degree `≤ D`. -/
theorem homogeneousComponent_mul_top {R : Type*} [CommSemiring R] {p q : MvPolynomial ι R}
    {D : ℕ} (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) :
    homogeneousComponent (D + D) (p * q) =
      homogeneousComponent D p * homogeneousComponent D q := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hsum : x.1.degree + x.2.degree = D + D := by rw [← map_add, hx, hd]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = D
    · have h2 : x.2.degree = D := by omega
      simp [h1, h2]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul]
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · rw [coeff_eq_zero_of_totalDegree_lt_degree (p := q) (by omega), mul_zero]
      · rw [coeff_eq_zero_of_totalDegree_lt_degree (p := p) (by omega), zero_mul]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exact absurd (by rw [← hx, map_add, h1, h2]) hd
    · simp
    · simp
    · simp

theorem coeff_cq (p : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (cq ι p).coeff d = starRingEnd ℂ (p.coeff d) := by
  simp [cq, coeff_map]

theorem totalDegree_cq_le (p : MvPolynomial ι ℂ) : (cq ι p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro d hd
  apply le_totalDegree
  rw [mem_support_iff] at hd ⊢
  rw [coeff_cq] at hd
  intro h
  exact hd (by simp [h])

theorem homogeneousComponent_cq (n : ℕ) (p : MvPolynomial ι ℂ) :
    homogeneousComponent n (cq ι p) = cq ι (homogeneousComponent n p) := by
  ext d
  rw [coeff_homogeneousComponent, coeff_cq, coeff_cq, coeff_homogeneousComponent]
  split_ifs <;> simp

/-- **A constant Hermitian norm forces constant entries.** -/
theorem totalDegree_eq_zero_of_hermitian {z w : MvPolynomial ι ℂ}
    (h : (z * cq ι z + w * cq ι w).totalDegree = 0) : z.totalDegree = 0 ∧ w.totalDegree = 0 := by
  set D := max z.totalDegree w.totalDegree with hD
  by_contra hne
  have hDpos : 0 < D := by
    rcases not_and_or.mp hne with h' | h' <;> omega
  have hz : z.totalDegree ≤ D := le_max_left _ _
  have hw : w.totalDegree ≤ D := le_max_right _ _
  have htop : homogeneousComponent (D + D) (z * cq ι z + w * cq ι w) = 0 :=
    homogeneousComponent_eq_zero _ _ (by omega)
  rw [map_add, homogeneousComponent_mul_top hz ((totalDegree_cq_le z).trans hz),
    homogeneousComponent_mul_top hw ((totalDegree_cq_le w).trans hw),
    homogeneousComponent_cq, homogeneousComponent_cq] at htop
  obtain ⟨hz0, hw0⟩ := aniso_poly htop
  rcases le_total w.totalDegree z.totalDegree with hle | hle
  · have hDz : D = z.totalDegree := max_eq_left hle
    have hzne : z ≠ 0 := by
      rintro rfl
      simp at hDz
      omega
    exact MvPolynomial.homogeneousComponent_totalDegree_ne_zero _ hzne (hDz ▸ hz0)
  · have hDw : D = w.totalDegree := max_eq_right hle
    have hwne : w ≠ 0 := by
      rintro rfl
      simp at hDw
      omega
    exact MvPolynomial.homogeneousComponent_totalDegree_ne_zero _ hwne (hDw ▸ hw0)

end DartLean.QuatMatrix
