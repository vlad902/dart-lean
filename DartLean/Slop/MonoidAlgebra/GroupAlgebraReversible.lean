module

public import DartLean.Slop.MonoidAlgebra.GroupAlgebraCoeff
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

namespace DartLean

/-! # Duo implies reversible, for a finite group algebra

For a finite group `G` and a commutative ring `k`, the group algebra `k[G]` is a **symmetric
algebra**: the trace `tr x = x_1` (the coefficient of the identity) gives an associative,
symmetric, nondegenerate bilinear form `⟨x, y⟩ = tr (x * y)`.  Symmetry is
`coeff_one_mul_comm` and nondegeneracy is `eq_zero_of_coeff_one_mul` below.

For such an algebra, `l.ann a = (aR)ᗮ` and `r.ann a = (Ra)ᗮ`, so **left duo implies reversible**:
if `aR ⊆ Ra` then `ab = 0` forces `tr (r (ba)) = tr ((ar) b) = tr ((sa) b) = tr (s (ab)) = 0` for
every `r`, whence `ba = 0`.  `reversible_of_mul_single` packages this.

This is the reusable half of Marks's Proposition 6 (G. Marks, *Reversible and symmetric rings*,
J. Pure Appl. Algebra **174** (2002), no. 3, 311–318, p. 316); it is what lets `PROP_000035`
(reversible) for a group algebra be *derived* from `PROP_000084` (duo) rather than re-certified
by a second finite case analysis. -/

open MonoidAlgebra

variable {k G : Type*} [CommSemiring k] [Group G] [Finite G]

/-- **The trace form is symmetric.**  `tr (x * y) = tr (y * x)`, where `tr z = z.coeff 1`. -/
theorem coeff_one_mul_comm (x y : MonoidAlgebra k G) :
    (x * y).coeff 1 = (y * x).coeff 1 := by
  have := Fintype.ofFinite G
  rw [coeff_mul_univ, coeff_mul_univ]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun h => by simp [mul_comm]

/-- **The trace form is nondegenerate.**  If `tr (r * z) = 0` for every `r`, then `z = 0`;
indeed `tr (g⁻¹ * z)` is the coefficient of `g` in `z`. -/
theorem eq_zero_of_coeff_one_mul (z : MonoidAlgebra k G)
    (h : ∀ r : MonoidAlgebra k G, (r * z).coeff 1 = 0) : z = 0 := by
  classical
  have := Fintype.ofFinite G
  refine (eq_zero_iff_coeff z).mpr fun g => ?_
  have hg := h (single g⁻¹ 1)
  rw [coeff_mul_univ] at hg
  simpa [Finsupp.single_apply, Finset.sum_ite_eq] using hg

omit [Finite G] in
/-- If `x * g ∈ k[G] * x` for every group element `g`, then `x * r ∈ k[G] * x` for every `r`,
by linearity in `r`. -/
theorem exists_mul_eq_mul_of_single
    (hduo : ∀ (x : MonoidAlgebra k G) (g : G), ∃ c, x * single g 1 = c * x)
    (x r : MonoidAlgebra k G) : ∃ s, x * r = s * x := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
      obtain ⟨c, hc⟩ := hduo x g
      exact ⟨c, by rwa [MonoidAlgebra.of_apply]⟩
  | add p q hp hq =>
      obtain ⟨s, hs⟩ := hp
      obtain ⟨t, ht⟩ := hq
      exact ⟨s + t, by rw [mul_add, hs, ht, add_mul]⟩
  | smul c p hp =>
      obtain ⟨s, hs⟩ := hp
      exact ⟨c • s, by rw [mul_smul_comm, hs, smul_mul_assoc]⟩

/-- **Left duo implies reversible for a finite group algebra.**  The hypothesis is exactly
`x · g ∈ k[G] · x` for every `x` and every group element `g`. -/
theorem reversible_of_mul_single
    (hduo : ∀ (x : MonoidAlgebra k G) (g : G), ∃ c, x * single g 1 = c * x)
    (x y : MonoidAlgebra k G) (hxy : x * y = 0) : y * x = 0 := by
  refine eq_zero_of_coeff_one_mul _ fun r => ?_
  obtain ⟨s, hs⟩ := exists_mul_eq_mul_of_single hduo x r
  calc (r * (y * x)).coeff 1 = ((r * y) * x).coeff 1 := by rw [mul_assoc]
    _ = (x * (r * y)).coeff 1 := coeff_one_mul_comm _ _
    _ = ((x * r) * y).coeff 1 := by rw [mul_assoc]
    _ = ((s * x) * y).coeff 1 := by rw [hs]
    _ = (s * (x * y)).coeff 1 := by rw [mul_assoc]
    _ = 0 := by rw [hxy, mul_zero]; simp

end DartLean
