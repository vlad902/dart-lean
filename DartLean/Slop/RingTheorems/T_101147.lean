module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Radicals.SimpleRing
public import DartLean.Slop.NCAdicCompletion.Engines

@[expose] public section

universe u

namespace DartLean

/-! # `T_101147` — semicommutative ∧ top simple ⟹ left UGP ring

**Proof.**  This project's own (DaRT's publications were searched for UGP / unique generator
together with semicommutative or top simple; none states this).
1. *Annihilators of nonzero elements lie in `J(R)`.*  Let `c b = 0` with `b ≠ 0` and suppose
   `c ∉ J`.  In the simple ring `R ⧸ J`, `c̄ ≠ 0` gives `∑ s̄ᵢ c̄ t̄ᵢ = 1`; put
   `w = ∑ sᵢ c tᵢ`.  Semicommutativity (`c b = 0 ⟹ c x b = 0`) gives `w b = 0`, and
   `w ≡ 1 mod J` is a unit, so `b = 0`, a contradiction.
2. *UGP (L).*  Let `R a = R b`: `a = r b`, `b = t a`.  If `b = 0` then `a = 0`.  Otherwise
   `a ≠ 0`, `(1 - t r) b = 0` and `(1 - r t) a = 0`, so `1 - t r, 1 - r t ∈ J`, hence `t r` and
   `r t` are units, so `r` is a unit and `a = r b`.

Top simple cannot be dropped (commutative rings need not have the unique generator property);
semicommutativity is used only through "left annihilators of elements are two-sided ideals".
-/

namespace SemicommTopSimpleUGP

variable {R : Type u} [Ring R]

/-- In a semicommutative top simple ring, a left annihilator of a nonzero element lies in the
Jacobson radical. -/
theorem mem_jacobson_of_mul_eq_zero (h32 : P_32 R) (h29 : P_29 R) {c b : R} (hcb : c * b = 0)
    (hb : b ≠ 0) : c ∈ Ring.jacobson R := by
  by_contra hc
  have : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have hπc : Ideal.Quotient.mk (Ring.jacobson R) c ≠ 0 :=
    fun h => hc (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨n, s, t, hst⟩ := SimpleRing.exists_sum_mul_mul_eq_one hπc
  choose lift hlift using Ideal.Quotient.mk_surjective (I := Ring.jacobson R)
  set w := ∑ i, lift (s i) * c * lift (t i) with hw
  have hwb : w * b = 0 := by
    rw [hw, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_assoc, mul_assoc, ← mul_assoc c, h32 c b hcb, mul_zero]
  have hπw : Ideal.Quotient.mk (Ring.jacobson R) w = 1 := by
    rw [hw, map_sum]
    simp only [map_mul, hlift]
    exact hst
  have hJ : 1 - w ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hπw, map_one, sub_self]
  have hu : IsUnit w := by
    simpa using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hJ
  exact hb ((hu.mul_right_eq_zero).mp hwb)

/-- Left UGP from semicommutative ∧ top simple. -/
theorem P_157_left (h32 : P_32 R) (h29 : P_29 R) : P_157.left R := by
  intro a b hab
  obtain ⟨r, hr⟩ : ∃ r : R, a = r * b := by
    have : a ∈ {x : R | ∃ r : R, x = r * a} := ⟨1, (one_mul a).symm⟩
    rwa [hab] at this
  obtain ⟨t, ht⟩ : ∃ t : R, b = t * a := by
    have : b ∈ {x : R | ∃ r : R, x = r * b} := ⟨1, (one_mul b).symm⟩
    rwa [← hab] at this
  by_cases hb : b = 0
  · exact ⟨1, isUnit_one, by rw [hr, hb, mul_zero, mul_zero]⟩
  have ha : a ≠ 0 := fun ha => hb (by rw [ht, ha, mul_zero])
  have h1 : (1 - t * r) * b = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← hr, ← ht, sub_self]
  have h2 : (1 - r * t) * a = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← ht, ← hr, sub_self]
  have htr : IsUnit (t * r) := by
    simpa using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
      (mem_jacobson_of_mul_eq_zero h32 h29 h1 hb)
  have hrt : IsUnit (r * t) := by
    simpa using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
      (mem_jacobson_of_mul_eq_zero h32 h29 h2 ha)
  exact ⟨r, NCAdicCompletion.isUnit_of_isUnit_mul_of_isUnit_mul hrt htr, hr⟩

end SemicommTopSimpleUGP

variable {R : Type u} [Ring R]

/-- **T_101147** (matching `T_101147/LOG.yaml`, `0:32 ∧ 0:29 ⟹ 2:157`): *a semicommutative top
simple ring has the unique generator property on the left.* -/
@[dart_ring_theorem]
theorem T_101147 : P_32 R ∧ P_29 R → P_157.left R :=
  fun ⟨h32, h29⟩ => SemicommTopSimpleUGP.P_157_left h32 h29

/-- Mirror of **T_101147** (`0:32 ∧ 0:29 ⟹ 3:157`): both hypotheses are symmetric, so this is
`T_101147` on `Rᵐᵒᵖ` (right annihilators of nonzero elements are two-sided and lie in `J(R)`). -/
theorem T_101147_right : P_32 R ∧ P_29 R → P_157.right R :=
  fun ⟨h32, h29⟩ => T_101147 (R := Rᵐᵒᵖ) ⟨P_32.symmetric h32, P_29.symmetric h29⟩

end DartLean
