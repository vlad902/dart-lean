module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Rings.R_128.Dimension

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000128 × PROP_000150` (Henselian local): **lacks**

`f = T² + T + 2` has `f(0) = 2 ∈ 𝔪` and `f'(0) = 1` a unit.  A root `a ∈ C_M` would give, after
clearing the denominator (`emb a · s = c`, `c, s ∈ C ⊆ ℚ[z₀]`), polynomials `p, q ∈ ℚ[X]`, `q ≠ 0`,
with `p² + pq + 2q² = 0` (`z₀` is transcendental).  Evaluating at a rational `t` with `q(t) ≠ 0`
contradicts the positive-definiteness of `u² + uv + 2v²` over `ℚ`. -/

namespace R_128

variable (prm : R_128.Param)

/-- No nonzero rational polynomial `q` admits `p` with `p² + pq + 2q² = 0`. -/
theorem quadForm_ne_zero {p q : ℚ[X]} (hq : q ≠ 0) : p ^ 2 + p * q + 2 * q ^ 2 ≠ 0 := by
  intro h
  obtain ⟨t, ht⟩ : ∃ t : ℚ, q.eval t ≠ 0 := by
    by_contra! hall
    exact hq (Polynomial.funext fun t => by simpa using hall t)
  have he := congrArg (Polynomial.eval t) h
  simp only [eval_add, eval_mul, eval_pow, eval_ofNat, eval_zero] at he
  have hpos : 0 < (q.eval t) ^ 2 := by positivity
  nlinarith [sq_nonneg (2 * p.eval t + q.eval t)]

end R_128

/-- **`RING_000128` is not Henselian.** -/
@[dart_ring_property]
theorem not_P_150_R_128 (prm : R_128.Param) : ¬ P_150 (R_128 prm) := by
  rintro ⟨_, hH⟩
  set F : Polynomial (R_128 prm) := X ^ 2 + X + C 2
  have hFm : F.Monic := by
    simp only [F]
    monicity!
  have h2 : (2 : R_128 prm) ∈ IsLocalRing.maximalIdeal (R_128 prm) := by
    rw [R_128.maximalIdeal_eq_span]
    exact Ideal.subset_span (by simp)
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian F hFm 0
    (by simpa [F] using h2) (by simp [F])
  have ha' : a ^ 2 + a + 2 = 0 := by simpa [F] using ha.eq_zero
  obtain ⟨c, s, hs, hcs⟩ := R_128.exists_mul_coe_eq prm a
  -- the relation in `ℤ_[2]`
  have hZ : (c : ℤ_[2]) ^ 2 + c * s + 2 * (s : ℤ_[2]) ^ 2 = 0 := by
    have := congrArg (R_128.emb prm) ha'
    simp only [map_add, map_pow, map_ofNat, map_zero] at this
    rw [← hcs]
    linear_combination (s : ℤ_[2]) ^ 2 * this
  have hQ : ((c : ℤ_[2]) : ℚ_[2]) ^ 2 + (c : ℚ_[2]) * (s : ℚ_[2]) + 2 * ((s : ℤ_[2]) : ℚ_[2]) ^ 2
      = 0 := by
    have := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hZ
    push_cast at this
    exact this
  obtain ⟨p, hp⟩ := R_128.exists_poly prm (R_128.coe_mem_polyAlg prm c.property)
  obtain ⟨q, hq⟩ := R_128.exists_poly prm (R_128.coe_mem_polyAlg prm s.property)
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : ((s : ℤ_[2]) : ℚ_[2]) = 0 := by rw [← hq, map_zero]
    have hs0 : (s : ℤ_[2]) = 0 := PadicInt.coe_eq_zero.mp this
    rw [hs0, norm_zero] at hs
    exact zero_ne_one hs
  refine R_128.quadForm_ne_zero hq0 (p := p) (R_128.aeval_injective prm ?_)
  rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hp, hq, map_zero, map_ofNat]
  exact hQ

end DartLean
