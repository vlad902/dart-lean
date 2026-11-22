module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_153.Def

@[expose] public section

namespace DartLean

open SkewPowerSeries

namespace R_153

/-- Even iterates of conjugation are the identity. -/
theorem gaussConj_iterate_two_mul (k : ℕ) (z : GaussRat) : (⇑gaussConj)^[2 * k] z = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by ring, Function.iterate_add_apply, ih]
    exact gaussConj_gaussConj z

/-- `σ^[a + 2b] = σ^[a]`. -/
theorem gaussConj_iterate_add_two_mul (a b : ℕ) (z : GaussRat) :
    (⇑gaussConj)^[a + 2 * b] z = (⇑gaussConj)^[a] z := by
  rw [Function.iterate_add_apply, gaussConj_iterate_two_mul]

/-- The involution `τ(∑ xⁿ aₙ) = ∑ xⁿ σⁿ(aₙ)` of `S = ℚ(i)[[x; σ]]`. -/
def tau (f : R_153Series) : R_153Series := ofCoeff fun n => (⇑gaussConj)^[n] (f.coeff n)

@[simp] theorem coeff_tau (f : R_153Series) (n : ℕ) :
    (tau f).coeff n = (⇑gaussConj)^[n] (f.coeff n) := rfl

theorem tau_tau (f : R_153Series) : tau (tau f) = f := by
  refine SkewPowerSeries.ext fun n => ?_
  simp only [coeff_tau]
  rw [← Function.iterate_add_apply, ← two_mul, gaussConj_iterate_two_mul]

theorem tau_add (f g : R_153Series) : tau (f + g) = tau f + tau g := by
  refine SkewPowerSeries.ext fun n => ?_
  simp only [coeff_tau, coeff_add]
  exact iterate_map_add gaussConj n _ _

theorem tau_mul (f g : R_153Series) : tau (f * g) = tau g * tau f := by
  refine SkewPowerSeries.ext fun n => ?_
  simp only [coeff_tau, coeff_mul, iterate_map_sum, _root_.iterate_map_mul]
  conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  rw [Finset.mem_antidiagonal] at hpq
  obtain ⟨p, q⟩ := pq
  simp only [Prod.swap_prod_mk] at hpq ⊢
  subst hpq
  rw [mul_comm]
  congr 1
  · rw [← Function.iterate_add_apply]
  · rw [← Function.iterate_add_apply, show p + q + q = p + 2 * q by ring,
      gaussConj_iterate_add_two_mul]

theorem tau_mem {f : R_153Series} (hf : f ∈ R_153Sub) : tau f ∈ R_153Sub := by
  simpa using hf

/-- The star structure on `R_153` given by `τ`. -/
@[instance_reducible]
def starRing : StarRing R_153 where
  star f := ⟨tau f.val, tau_mem f.property⟩
  star_involutive f := Subtype.ext (tau_tau f.val)
  star_mul f g := Subtype.ext (tau_mul f.val g.val)
  star_add f g := Subtype.ext (tau_add f.val g.val)

end R_153

/-- **`RING_000153` is involutive** (`PROP_000163`): `τ(∑ xⁿ aₙ) = ∑ xⁿ σⁿ(aₙ)` is an
anti-automorphism of order `2` of `ℚ(i)[[x; σ]]` (it uses `σ² = 1` and that `ℚ(i)` is
commutative) fixing constant terms, hence preserving `R_153`. -/
@[dart_ring_property]
theorem P_163_R_153 : P_163 R_153 := ⟨R_153.starRing⟩

end DartLean
