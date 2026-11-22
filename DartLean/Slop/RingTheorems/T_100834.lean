module

public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.Products.PiIndicatorBaer

@[expose] public section

universe u

namespace DartLean

/-! # `T_100834` — top simple ∧ left Rickart ⟹ prime

**Citation.** None; the argument
is elementary.

**Proof.** Let `R/J` be simple and `R` left Rickart, and let `a R b = 0` with `b ≠ 0`.
1. `l(b) = R e` for an idempotent `e`, and `e ≠ 1` since `b ≠ 0`; so `f = 1 - e` is a nonzero
   idempotent.  Every `x ∈ R e` has `x f = 0`, and `a r ∈ l(b)` for every `r`, so `a r f = 0`.
2. `f ∉ J`: otherwise `e = 1 - f` is an idempotent unit, so `e = 1`.
3. `N = {z | ∀ r, a r z = 0}` is a two-sided ideal containing `f`; its image in the simple ring
   `R/J` is a two-sided ideal containing `f̄ ≠ 0`, hence everything.  So some `z ∈ N` has
   `1 - z ∈ J`, making `z` a unit, and `a z = 0` gives `a = 0`.

Only "every nonzero idempotent generates `R` modulo `J`" is used from top simplicity.  It cannot be
weakened to `R/J` prime (step 3 then only gives `a ∈ J`), and Rickart cannot be dropped
(`ℝ[x]/(x²)` is local, hence top simple, and not prime).
-/

namespace TopSimpleRickart

variable {R : Type u} [Ring R]

/-- A nonzero idempotent is not in the Jacobson radical. -/
theorem notMem_jacobson_of_isIdempotentElem {f : R} (hf : IsIdempotentElem f) (hf0 : f ≠ 0) :
    f ∉ Ring.jacobson R := by
  intro hJ
  have hu : IsUnit (1 - f) := DartLean.FPFKasch.isUnit_of_one_sub_mem (by rwa [sub_sub_cancel])
  have h1 : 1 - f = 1 := by
    apply hu.mul_left_cancel
    rw [hf.one_sub.eq, mul_one]
  exact hf0 (by simpa using h1)

/-- **Key step.** In a top simple ring, `a R f = 0` with `f` a nonzero idempotent forces
`a = 0`. -/
theorem eq_zero_of_forall_mul_mul_eq_zero (hs : IsSimpleRing (R ⧸ Ring.jacobson R))
    {a f : R} (hf : IsIdempotentElem f) (hf0 : f ≠ 0) (ha : ∀ r, a * r * f = 0) : a = 0 := by
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  let M : TwoSidedIdeal (R ⧸ Ring.jacobson R) := TwoSidedIdeal.mk'
    {q | ∃ z : R, π z = q ∧ ∀ r, a * r * z = 0}
    ⟨0, map_zero π, fun r => mul_zero _⟩
    (by
      rintro _ _ ⟨z₁, rfl, h₁⟩ ⟨z₂, rfl, h₂⟩
      exact ⟨z₁ + z₂, map_add π _ _, fun r => by rw [mul_add, h₁, h₂, add_zero]⟩)
    (by
      rintro _ ⟨z, rfl, h⟩
      exact ⟨-z, map_neg π _, fun r => by rw [mul_neg, h, neg_zero]⟩)
    (by
      rintro x _ ⟨z, rfl, h⟩
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨t * z, map_mul π _ _, fun r => by rw [← mul_assoc, mul_assoc a, h]⟩)
    (by
      rintro _ y ⟨z, rfl, h⟩
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨z * t, map_mul π _ _, fun r => by rw [← mul_assoc, h, zero_mul]⟩)
  have hfM : π f ∈ M := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨f, rfl, ha⟩
  have hfne : π f ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact notMem_jacobson_of_isIdempotentElem hf hf0
  have hM : M = ⊤ := by
    rcases hs.simple.eq_bot_or_eq_top M with h | h
    · rw [h, TwoSidedIdeal.mem_bot] at hfM
      exact absurd hfM hfne
    · exact h
  have h1 : (1 : R ⧸ Ring.jacobson R) ∈ M := hM ▸ TwoSidedIdeal.mem_top _
  obtain ⟨z, hz, hza⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h1
  have hJ : 1 - z ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    change 1 - π z = 0
    rw [hz, sub_self]
  have hu := DartLean.FPFKasch.isUnit_of_one_sub_mem hJ
  have : a * z = 0 := by simpa using hza 1
  exact (hu.mul_left_eq_zero).mp this

end TopSimpleRickart

variable {R : Type u} [Ring R]

/-- **T_100834** (`T_100834/LOG.yaml`, side codes `0:29 ∧ 2:72 ⟹ 0:9`): *top simple ∧ left Rickart
⟹ prime.* -/
@[dart_ring_theorem]
theorem T_100834 : P_29 R ∧ P_72.left R → P_9 R := by
  rintro ⟨h29, h72⟩ a b hab
  by_cases hb : b = 0
  · exact Or.inr hb
  left
  obtain ⟨e, he, hspan⟩ := P_72_left_iff_exists_isIdempotentElem.mp h72 b
  have hfix : ∀ x : R, x * b = 0 → x * (1 - e) = 0 := by
    intro x hx
    have hmem : x ∈ Ideal.span {e} := by rw [← hspan]; simpa using hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hmem
    rw [mul_sub, mul_one, mul_assoc, he.eq, sub_self]
  have hf0 : 1 - e ≠ 0 := by
    intro h
    have he1 : e = 1 := (sub_eq_zero.mp h).symm
    have hmem : e ∈ leftAnnihilator ({b} : Set R) := by
      rw [hspan]; exact Ideal.mem_span_singleton_self e
    apply hb
    simpa [he1] using hmem
  exact TopSimpleRickart.eq_zero_of_forall_mul_mul_eq_zero h29 he.one_sub hf0
    fun r => hfix (a * r) (hab r)

/-- **T_100834, mirror** (side codes `0:29 ∧ 3:72 ⟹ 0:9`): *top simple ∧ right Rickart ⟹ prime.* -/
theorem T_100834_right : P_29 R ∧ P_72.right R → P_9 R := by
  rintro ⟨h29, h72⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_9).mpr
    (T_100834 (R := Rᵐᵒᵖ) ⟨P_29.symmetric h29, h72⟩)

end DartLean
