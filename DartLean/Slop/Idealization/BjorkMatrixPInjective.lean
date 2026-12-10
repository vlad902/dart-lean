module

public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Idealization.SkewSquareZero

@[expose] public section

/-! # Principal injectivity of the Björk ring is not a matrix invariant

Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in Math. 158 (2003), **Example 5.37**
(with Prop. 5.36 and Example 5.22): the Björk ring is (right) P-injective, while its `2 × 2`
matrix ring is not.  In this repo's left-handed convention the witness is
`Dual k = (k × k, (a, b)(c, d) = (ac, φ(a)d + bc))`, the opposite of the Björk ring
`k[x; φ]/(x²)` (`RING_000110`); `M₂(RING_000110)` is `RING_000026`:

* `P_95_left_dual`: `Dual k` is left P-injective for **any** field endomorphism `φ` — by the
  annihilator criterion `P_95_iff`, the only non-unit, nonzero case is `a = (0, a₁)`, whose left
  annihilator is the radical `0 ⊕ k`, forcing `b = (0, b₁) = a · (b₁/a₁, 0)`.
* `not_P_95_left_matrix_dual`: if `φ` is not onto, pick `v ∉ φ(k)` and set
  `a = [[(0,1), 0], [(0,v), 0]]`, `b = [[(0,1), 0], [0, 0]]`.  Since `1, v` are `φ(k)`-independent,
  `z a = 0` forces the constant terms of `z`'s first column to vanish, so `z b = 0`; but
  `b = a c` would need `c₀₀` to have constant term `1` (entry `(0,0)`) and `v · 1 = 0`
  (entry `(1,0)`).  This is the "projection `Xt ⊕ Yt → Xt` is not a multiplication" of Example 5.22.
-/

namespace DartLean

namespace SkewSquareZero

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℕ) k]

theorem pair_inj {a b c d : k} : pair a b = pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrArg TrivSqZeroExt.fst h, congrArg (fun z : Dual k => (TrivSqZeroExt.snd z).val) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem pair_zero_eq_zero_iff {w : k} : pair 0 w = 0 ↔ w = 0 := by
  rw [pair_eq_zero_iff]; simp

theorem pair_zero_add (u w : k) : pair 0 u + pair 0 w = pair (0 : k) (u + w) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · exact add_zero (0 : k)
  · rfl

theorem mul_pair_zero (z : Dual k) (w : k) :
    z * pair 0 w = pair 0 (SkewPolynomial.φ (TrivSqZeroExt.fst z) * w) := by
  induction z using pair_cases with
  | _ a b => rw [pair_mul]; simp

theorem pair_zero_mul (w : k) (z : Dual k) :
    pair 0 w * z = pair 0 (w * TrivSqZeroExt.fst z) := by
  induction z using pair_cases with
  | _ c d => rw [pair_mul]; simp

/-- **`Dual k` is left P-injective**, for any twist `φ`. -/
theorem P_95_left_dual : P_95.left (Dual k) := by
  rw [P_95_iff]
  intro a b hab
  induction a using pair_cases with
  | _ a₀ a₁ =>
  by_cases h₀ : a₀ = 0
  · subst h₀
    by_cases h₁ : a₁ = 0
    · subst h₁
      have hb := hab 1 (by rw [one_mul]; rfl)
      rw [one_mul] at hb
      exact ⟨0, by rw [hb, mul_zero]⟩
    · induction b using pair_cases with
      | _ b₀ b₁ =>
      have hb := hab (pair 0 1) (by rw [pair_zero_mul]; simp; rfl)
      rw [pair_mul, pair_eq_zero_iff] at hb
      have hb₀ : b₀ = 0 := by simpa using hb.2
      subst hb₀
      refine ⟨pair (b₁ / a₁) 0, ?_⟩
      rw [pair_mul, pair_inj]
      refine ⟨by simp, ?_⟩
      simp [mul_div_cancel₀ _ h₁]
  · obtain ⟨u, hu⟩ := isUnit_pair (b := a₁) h₀
    refine ⟨↑u⁻¹ * b, ?_⟩
    rw [← mul_assoc, ← hu, Units.mul_inv, one_mul]

/-- **`M₂(Dual k)` is not left P-injective** once `φ` is not onto. -/
theorem not_P_95_left_matrix_dual
    (hφ : ¬ Function.Surjective ⇑(SkewPolynomial.φ : k →+* k)) :
    ¬ P_95.left (Matrix (Fin 2) (Fin 2) (Dual k)) := by
  obtain ⟨v, hv⟩ := exists_not_mem_range hφ
  rw [P_95_iff]
  intro h
  let a : Matrix (Fin 2) (Fin 2) (Dual k) := !![pair 0 1, 0; pair 0 v, 0]
  let b : Matrix (Fin 2) (Fin 2) (Dual k) := !![pair 0 1, 0; 0, 0]
  obtain ⟨c, hc⟩ := h a b fun z hz => by
    refine Matrix.ext fun i j => ?_
    have hi := congrFun (congrFun hz i) 0
    simp only [a, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply,
      Matrix.empty_val'] at hi
    rw [mul_pair_zero, mul_pair_zero, pair_zero_add, pair_zero_eq_zero_iff] at hi
    have hp : SkewPolynomial.φ (TrivSqZeroExt.fst (z i 0)) = 0 := by
      by_cases hr : SkewPolynomial.φ (TrivSqZeroExt.fst (z i 1)) = 0
      · simpa [hr] using hi
      · exfalso
        refine hv (-(TrivSqZeroExt.fst (z i 0)) / TrivSqZeroExt.fst (z i 1)) ?_
        have hr' : TrivSqZeroExt.fst (z i 1) ≠ 0 := fun h0 => hr (by rw [h0, map_zero])
        rw [map_div₀, map_neg]
        field_simp
        exact neg_eq_of_add_eq_zero_right (by simpa using hi)
    fin_cases j <;>
      simp [b, Matrix.mul_apply, Fin.sum_univ_two, mul_pair_zero, hp, pair_zero_eq_zero_iff]
  have h00 := congrFun (congrFun hc 0) 0
  have h10 := congrFun (congrFun hc 1) 0
  simp only [a, b, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.empty_val', zero_mul, add_zero, pair_zero_mul] at h00 h10
  have h1 : TrivSqZeroExt.fst (c 0 0) = 1 := by
    have := (pair_inj.mp h00).2
    simpa using this.symm
  rw [h1, mul_one, eq_comm, pair_zero_eq_zero_iff] at h10
  exact hv 0 (by rw [map_zero, h10])

end SkewSquareZero

end DartLean
