module

public import DartLean.Slop.Injectivity.SemiprimeCentralMinimalHelpers
public import DartLean.Slop.RingProperties.P_156.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100753` — semiprime ∧ McCoy (R) ⟹ simple-injective (L) ∧ (R)

**Proof** (`SemiprimeMcCoySimpleInjective.central_of_P_156_left`, stated for the left McCoy
condition of `P_156.toPred`; the row follows in `Rᵐᵒᵖ`).  Let `S e` be a minimal left ideal,
`e² = e`, and suppose `u = e r (1 - e) ≠ 0`.  Then `u² = 0`, `e u = u = u (1 - e)`, and
`f = e - u x`, `g = (1 - e) + u x` are nonzero with `f g = 0` in `S[x]`.  Left McCoy gives `c ≠ 0`
with `c g = 0`, i.e. `c (1 - e) = 0` and `c u = 0`.  So `c = c e ∈ S e`, and by minimality
`S c = S e`; writing `e = a c` gives `u = e u = a c u = 0`, a contradiction.  Hence
`e S (1 - e) = 0`, and semiprimeness kills `(1 - e) S e` too (`y = (1 - e) r e` has `y S y = 0`),
so `e` is central.  Central minimal idempotents in a semiprime ring give simple-injectivity on
both sides (`SemiprimeCentralMinimal.P_107_left_and_right_of_central`, shared with T_100604/T_100605).

"Semiprime" cannot be dropped: `k[x,y]/(x,y)²` is commutative (so McCoy on both sides) but not
simple-injective.

**Citation.**  None: no published statement of this implication is known; this is the project's own proof. -/

namespace SemiprimeMcCoySimpleInjective

open Polynomial

variable {S : Type u} [Ring S]

/-- **Left McCoy kills `e S (1 - e)` over a minimal left ideal `S e`.**  No semiprimeness is
needed. -/
theorem mul_mul_one_sub_eq_zero (h : P_156.toPred S) {e : S} (he : IsIdempotentElem e)
    (hI : IsAtom (Ideal.span ({e} : Set S))) (r : S) : e * r * (1 - e) = 0 := by
  by_contra hu
  set u := e * r * (1 - e) with hudef
  have hee : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hEe : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have heu : e * u = u := by rw [hudef, ← mul_assoc, ← mul_assoc, he.eq]
  have hE : (1 - e) * (1 - e) = 1 - e := by
    rw [mul_sub, mul_one, hEe, sub_zero]
  have huE : u * (1 - e) = u := by rw [hudef, mul_assoc, hE]
  have huu : u * u = 0 := by
    calc u * u = e * r * ((1 - e) * e) * r * (1 - e) := by rw [hudef]; noncomm_ring
      _ = 0 := by rw [hEe, mul_zero, zero_mul, zero_mul]
  have hue : u * e = 0 := by
    rw [← huE, mul_assoc, hEe, mul_zero]
  clear_value u
  set f : S[X] := C e - C u * X with hf
  set g : S[X] := C (1 - e) + C u * X with hg
  have hfg : f * g = 0 := by
    have key : f * g = C e * C (1 - e) + (C e * C u - C u * C (1 - e)) * X -
        C u * C u * X ^ 2 := by
      rw [hf, hg]
      generalize C (1 - e) = E
      simp only [sub_mul, mul_add, mul_assoc, X_mul, pow_two]
      abel
    rw [key, ← C_mul, ← C_mul, ← C_mul, ← C_mul, hee, heu, huE, huu, sub_self, C_0, zero_mul,
      zero_mul, add_zero, sub_zero]
  have he0 : e ≠ 0 := fun h0 => hI.1 (by rw [h0, Ideal.span_singleton_eq_bot])
  have hf0 : f ≠ 0 := fun h0 => he0 (by
    have := congrArg (·.coeff 0) h0
    simpa [hf] using this)
  have hg0 : g ≠ 0 := fun h0 => hu (by
    have := congrArg (·.coeff 1) h0
    simpa [hg, coeff_one] using this)
  obtain ⟨c, hc0, hcg⟩ := h f g hf0 hg0 hfg
  have hc1 : c * (1 - e) = 0 := by
    have := congrArg (·.coeff 0) hcg
    simpa [hg] using this
  have hcu : c * u = 0 := by
    have := congrArg (·.coeff 1) hcg
    simpa [hg, coeff_one] using this
  have hce : c * e = c := by
    rw [mul_sub, mul_one, sub_eq_zero] at hc1
    exact hc1.symm
  have hle : Ideal.span ({c} : Set S) ≤ Ideal.span {e} :=
    (Ideal.span_singleton_le_iff_mem _).2 (hce ▸ Ideal.mul_mem_left _ _
      (Ideal.mem_span_singleton_self e))
  have hne : Ideal.span ({c} : Set S) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hc0
  have heq := (hI.le_iff.mp hle).resolve_left hne
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (heq ▸ Ideal.mem_span_singleton_self e :
    e ∈ Ideal.span ({c} : Set S))
  apply hu
  rw [← heu, ← ha, mul_assoc, hcu, mul_zero]

/-- **Semiprime ∧ left McCoy ⟹ every minimal idempotent is central.** -/
theorem central_of_P_156_left (h11 : P_11 S) (h : P_156.toPred S) (e : S)
    (he : IsIdempotentElem e) (hI : IsAtom (Ideal.span ({e} : Set S))) (r : S) :
    e * r = r * e := by
  have hx := mul_mul_one_sub_eq_zero h he hI
  have hre : ∀ r : S, e * r = e * r * e := fun r => by
    have := hx r
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this
  have hy : (1 - e) * r * e = 0 := h11 _ fun s => by
    calc (1 - e) * r * e * s * ((1 - e) * r * e)
        = (1 - e) * r * (e * (s * (1 - e)) * (1 - e)) * r * e := by
          have hE : (1 - e) * (1 - e) = 1 - e := by
            rw [mul_sub, mul_one, sub_mul, one_mul, he.eq, sub_self, sub_zero]
          calc (1 - e) * r * e * s * ((1 - e) * r * e)
              = (1 - e) * r * (e * s * (1 - e)) * r * e := by noncomm_ring
            _ = (1 - e) * r * (e * (s * (1 - e)) * (1 - e)) * r * e := by
              rw [mul_assoc e s (1 - e), mul_assoc e (s * (1 - e)) (1 - e), mul_assoc s, hE]
      _ = 0 := by rw [← mul_assoc e, hx, zero_mul, mul_zero, zero_mul, zero_mul]
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at hy
  rw [hre r, ← hy]

/-- **T_100753 core (left McCoy).**  Semiprime ∧ left McCoy ⟹ simple-injective on both sides. -/
theorem P_107_of_P_11_of_P_156_left (h11 : P_11 S) (h : P_156.left S) :
    P_107.left S ∧ P_107.right S :=
  SemiprimeCentralMinimal.P_107_left_and_right_of_central h11 (central_of_P_156_left h11 h)

end SemiprimeMcCoySimpleInjective

variable {R : Type u} [Ring R]

/-- **T_100753** (`0:11 ∧ 3:156 ⟹ 2:107 ∧ 3:107`): *a semiprime right McCoy ring is simple-injective
on both sides.* -/
@[dart_ring_theorem]
theorem T_100753 : P_11 R ∧ P_156.right R → P_107.left R ∧ P_107.right R := by
  rintro ⟨h11, h156⟩
  obtain ⟨hl, hr⟩ := SemiprimeMcCoySimpleInjective.P_107_of_P_11_of_P_156_left (S := Rᵐᵒᵖ)
    (P_11.symmetric h11) h156
  exact ⟨(RingProperty.left_iff_right_op R).mpr hr, hl⟩

/-- **T_100753, mirror** (`0:11 ∧ 2:156 ⟹ 2:107 ∧ 3:107`). -/
theorem T_100753_left : P_11 R ∧ P_156.left R → P_107.left R ∧ P_107.right R := by
  rintro ⟨h11, h156⟩
  exact SemiprimeMcCoySimpleInjective.P_107_of_P_11_of_P_156_left h11 h156

end DartLean
