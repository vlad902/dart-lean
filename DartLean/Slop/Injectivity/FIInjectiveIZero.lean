module

public import DartLean.Slop.Injectivity.FIInjectiveSemilocal
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Left FI-injective rings that are `I₀`

Engines of `p48_of_P_108_right` (right FI ∧ ACC on left annihilators ⟹ `I₀`) and `T_100748`.  Left-handed throughout: `P_108.left S` extends a
left-linear map out of a left ideal with finitely generated image to a right multiplication.

For `a ∉ J` the shift `c ∈ a S` (`FISemilocal.exists_shift_of_not_mem`) has `l(c) = l(c²)`, so
left P-injectivity gives `c = c² x`.  Put `e = c x`; then `c e = c`, `e ∈ c S`, and
`c (e² - e) = 0`.  Whenever `e - e²` is nilpotent, `f = 1 - (1 - eⁿ)ⁿ` is a nonzero idempotent
of `c S ⊆ a S` (`c f = c`), and the usual transfer puts a nonzero idempotent in `S a`.

* **`p48_of_acc`**: ACC on right annihilators stops `r(c) ⊆ r(c²) ⊆ ⋯`; since `c S = cⁿ S` this forces
  `c S ∩ r(c) = 0`, so `e² = e`.
* **T_100748**: `c (1 - e) = 0` gives `((1 - e) c)² = 0`, and `e - e² = (1 - e) c · x` is nilpotent
  as soon as square-zero elements generate nil right ideals (e.g. in an NI ring).
-/

namespace FIIZero

variable {S : Type u} [Ring S]

/-- **The regular shift.**  For `a ∉ J(S)` in a left FI-injective ring there is a nonzero
`c ∈ a S` and `x` with `c² x = c`. -/
theorem exists_shift (hL : P_108.left S) {a : S} (ha : a ∉ Ring.jacobson S) :
    ∃ c x : S, (∃ s, c = a * s) ∧ c ≠ 0 ∧ c * c * x = c := by
  obtain ⟨c, hcs, -, hcJ, hc1, -⟩ := FISemilocal.exists_shift_of_not_mem hL ha
  obtain ⟨x, hx⟩ := (P_95_iff S).mp (T_160 hL) (c * c) c fun y hy =>
    hc1 y (by rw [mul_assoc]; exact hy)
  exact ⟨c, x, hcs, fun h => hcJ (h ▸ (Ring.jacobson S).zero_mem), hx.symm⟩

/-- **Lifting `e = c x`.**  If `c ≠ 0`, `c² x = c` and `e - e²` is nilpotent for `e = c x`, then
`c S` contains a nonzero idempotent. -/
theorem exists_idem_of_isNilpotent {c x : S} (hc : c ≠ 0) (hcx : c * c * x = c)
    (hn : IsNilpotent (c * x - (c * x) ^ 2)) :
    ∃ f : S, IsIdempotentElem f ∧ (∃ t, f = c * t) ∧ f ≠ 0 := by
  set e := c * x with he
  obtain ⟨n, hn⟩ := hn
  have hce : c * e = c := by rw [he, ← mul_assoc, hcx]
  rcases n with - | m
  · exact absurd (by simpa using congrArg (· * c) hn : c = 0) hc
  have hcpow : ∀ k : ℕ, c * e ^ k = c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, hce]
  refine ⟨1 - (1 - e ^ (m + 1)) ^ (m + 1), isIdempotentElem_one_sub_one_sub_pow_pow _ _ hn,
    ?_, fun h0 => hc ?_⟩
  · obtain ⟨k, hk⟩ := (Commute.one_left (1 - e ^ (m + 1))).sub_dvd_pow_sub_pow (m + 1)
    rw [sub_sub_cancel, one_pow] at hk
    exact ⟨x * e ^ m * k, by rw [hk, pow_succ', he]; simp only [mul_assoc]⟩
  · have h1 : c * (1 - e ^ (m + 1)) = 0 := by rw [mul_sub, mul_one, hcpow, sub_self]
    have h2 : c * (1 - e ^ (m + 1)) ^ (m + 1) = 0 := by rw [pow_succ', ← mul_assoc, h1, zero_mul]
    calc c = c * (1 - (1 - e ^ (m + 1)) ^ (m + 1)) := by rw [mul_sub, h2, mul_one, sub_zero]
      _ = 0 := by rw [h0, mul_zero]

/-- **Transfer to `P_48`.**  If every `a ∉ J` has a nonzero idempotent in `a S`, then `S` is
`I₀`: for an idempotent `a t`, `t (a t) a ∈ S a` is idempotent and `a (t (a t) a) t = a t`. -/
theorem p48_of_forall (h : ∀ a : S, a ∉ Ring.jacobson S →
    ∃ f : S, IsIdempotentElem f ∧ (∃ t, f = a * t) ∧ f ≠ 0) : P_48 S := by
  intro I hI
  obtain ⟨a, haI, haJ⟩ := Set.not_subset.mp hI
  obtain ⟨g, hg, ⟨t, rfl⟩, hg0⟩ := h a haJ
  refine ⟨t * (a * t) * a, I.mul_mem_left _ haI, ?_, fun h0 => hg0 ?_⟩
  · change t * (a * t) * a * (t * (a * t) * a) = t * (a * t) * a
    calc t * (a * t) * a * (t * (a * t) * a) = t * ((a * t) * (a * t) * (a * t)) * a := by
          simp only [mul_assoc]
      _ = t * (a * t) * a := by rw [hg.eq, hg.eq]
  · calc a * t = (a * t) * (a * t) * (a * t) := by rw [hg.eq, hg.eq]
      _ = a * (t * (a * t) * a) * t := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- **Common core.**  In a left FI-injective ring, if for every `c ≠ 0, x` with `c² x = c` the
element `c x - (c x)²` is nilpotent, then the ring is `I₀`. -/
theorem p48_of_isNilpotent (hL : P_108.left S)
    (hnil : ∀ c x : S, c ≠ 0 → c * c * x = c → IsNilpotent (c * x - (c * x) ^ 2)) : P_48 S := by
  refine p48_of_forall fun a ha => ?_
  obtain ⟨c, x, ⟨s, rfl⟩, hc, hcx⟩ := exists_shift hL ha
  obtain ⟨f, hf, ⟨t, rfl⟩, hf0⟩ := exists_idem_of_isNilpotent hc hcx (hnil _ x hc hcx)
  exact ⟨_, hf, ⟨s * t, (mul_assoc _ _ _)⟩, hf0⟩

/-- `c ∈ cᵏ⁺¹ S` whenever `c² x = c`. -/
theorem exists_eq_pow_mul {c x : S} (hcx : c * c * x = c) (k : ℕ) : ∃ t, c = c ^ (k + 1) * t := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t * x, ?_⟩
    calc c = c * c * x := hcx.symm
      _ = c * (c ^ (k + 1) * t) * x := by rw [← ht]
      _ = c ^ (k + 1 + 1) * (t * x) := by rw [pow_succ' c (k + 1)]; simp only [mul_assoc]

/-- **`p48_of_acc` core.**  With ACC on right annihilators (`P_89.right`), `c² x = c` forces
`(c x)² = c x`: the chain `r(cⁿ⁺¹)` stops at some `n`, and `w = (c x)² - c x` lies in
`c S = cⁿ⁺¹ S` with `c w = 0`. -/
theorem idem_of_acc (hacc : P_89.right S) {c x : S} (hcx : c * c * x = c) :
    (c * x) * (c * x) = c * x := by
  have hop : ∀ (b : Sᵐᵒᵖ) (y : S), b * op y = 0 ↔ y * b.unop = 0 := fun b y => by
    rw [show b * op y = op (y * b.unop) by simp, op_eq_zero_iff]
  set F : ℕ → Set Sᵐᵒᵖ := fun n => {b | ∀ y ∈ ({op (c ^ (n + 1))} : Set Sᵐᵒᵖ), b * y = 0}
  have hF : ∀ n b, b ∈ F n ↔ c ^ (n + 1) * b.unop = 0 := fun n b => by
    simp only [F, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, hop]
  obtain ⟨n, hn⟩ := hacc F (fun n => ⟨_, rfl⟩) fun n b hb => by
    rw [hF] at hb ⊢
    rw [pow_succ', mul_assoc, hb, mul_zero]
  obtain ⟨t, ht⟩ := exists_eq_pow_mul hcx n
  have hw : c * x * (c * x) - c * x = c * (x * c * x - x) := by noncomm_ring
  have hcw : c * (c * x * (c * x) - c * x) = 0 := by
    rw [show c * (c * x * (c * x) - c * x) = (c * c * x) * c * x - c * c * x by noncomm_ring,
      hcx, hcx, sub_self]
  have hmem : op (t * (x * c * x - x)) ∈ F (n + 1) := by
    rw [hF, unop_op, pow_succ', mul_assoc, ← mul_assoc _ t, ← ht, ← hw, hcw]
  have h0 := (hF n _).mp (hn hmem)
  rw [unop_op, ← mul_assoc, ← ht, ← hw] at h0
  exact sub_eq_zero.mp h0

/-- **Left-handed form**: left FI-injective ∧ ACC on right annihilators ⟹ `I₀`. -/
theorem p48_of_acc (hL : P_108.left S) (hacc : P_89.right S) : P_48 S :=
  p48_of_isNilpotent hL fun _ _ _ hcx => ⟨1, by rw [pow_two, idem_of_acc hacc hcx]; simp⟩

/-- **T_100748 core, sharpened.**  Left FI-injective, and every square-zero element generates a nil
right ideal (`t² = 0 ⟹ t r` nilpotent) ⟹ `I₀`.  Here `t = (1 - e) c` with `e = c x` has
`t² = (1 - e) (c (1 - e)) c = 0`, and `e - e² = t x`. -/
theorem p48_of_sq_zero (hL : P_108.left S)
    (hsq : ∀ t r : S, t * t = 0 → IsNilpotent (t * r)) : P_48 S := by
  refine p48_of_isNilpotent hL fun c x _ hcx => ?_
  have hce : c * (1 - c * x) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hcx, sub_self]
  have ht : (1 - c * x) * c * ((1 - c * x) * c) = 0 := by
    rw [show (1 - c * x) * c * ((1 - c * x) * c) = (1 - c * x) * (c * (1 - c * x)) * c by
      simp only [mul_assoc], hce, mul_zero, zero_mul]
  convert hsq _ x ht using 1
  noncomm_ring

/-- **T_100748, left-handed**: left FI-injective ∧ NI ⟹ `I₀`. -/
theorem p48_of_ni (hL : P_108.left S) (h33 : P_33 S) : P_48 S :=
  p48_of_sq_zero hL fun t r ht => h33.2.2 t r ⟨2, by rw [pow_two, ht]⟩

/-- **Right FI-injective ∧ ACC on left annihilators ⟹ `I₀`**: `p48_of_acc` on `Rᵐᵒᵖ`. -/
theorem p48_of_P_108_right {R : Type*} [Ring R] (hR : P_108.right R) (hacc : P_89.left R) :
    P_48 R :=
  (SymmetricRingProperty.symmetric_iff R P_48).mpr
    (p48_of_acc (S := Rᵐᵒᵖ) hR (RingProperty.right_op_of_left R hacc))

end FIIZero

end DartLean
