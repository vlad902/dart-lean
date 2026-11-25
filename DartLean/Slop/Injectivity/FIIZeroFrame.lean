module

public import DartLean.Slop.Injectivity.FIInjectiveACCP

@[expose] public section

universe u

/-! # The projection frame for left FI-injective `I₀` arguments

Shared reduction for rules concluding `I₀` (`P_48`) from left FI-injectivity.  For `a ∉ J(R)` left
P-injectivity (`T_160`) makes `l(a)` non-essential, so some `c ≠ 0` has `R c ∩ l(a) = 0`.  Let
`K ⊇ l(a)` be maximal disjoint from `R c`; FI-injectivity gives `v` with `K v = 0` and `c v = c`.
Since `l(v²) ≤ K ≤ l(v)`, P-injectivity gives `v = v² t`.  In this *frame*:

* every `y` with `l(v) ⊆ l(y)` and `c y = 0` lies in `J(R)` (its left annihilator contains the
  essential left ideal `K ⊕ R c`);
* if moreover `v t v = v`, then `z = v t` is a nonzero idempotent (`c z = c`) with
  `l(a) ⊆ l(z)`, so `z ∈ a R` and `FIIZero.p48_of_forall` applies.

So a left FI-injective ring is `I₀` as soon as `v t v = v` holds in every frame (`p48_of_frame`).
-/

namespace DartLean.FIIZeroFrame

open MulOpposite

variable {R : Type u} [Ring R]

/-- **The frame reduction.**  A left FI-injective ring is `I₀` if, whenever `c ≠ 0`, `c v = c`,
`v v t = v`, and every `y` with `l(v) ⊆ l(y)` and `c y = 0` lies in `J(R)`, also `v t v = v`. -/
theorem p48_of_frame (hL : P_108.left R)
    (H : ∀ c v t : R, c ≠ 0 → c * v = c → v * v * t = v →
      (∀ y, (∀ x, x * v = 0 → x * y = 0) → c * y = 0 → y ∈ Ring.jacobson R) →
      v * t * v = v) : P_48 R := by
  have hpi := T_160 hL
  refine FIIZero.p48_of_forall fun a ha => ?_
  obtain ⟨c, hc, hdisj⟩ := FIACCP.exists_disjoint_of_not_mem hpi ha
  obtain ⟨K, haK, hK⟩ := exists_maximal_disjoint_of_le hdisj
  obtain ⟨v, hvK, hvC⟩ :=
    FIInjective.exists_mul_of_disjoint hL hK.1.symm (Submodule.fg_span_singleton c)
  have hcv : c * v = c := hvC c (Ideal.mem_span_singleton_self c)
  obtain ⟨t, hvvt⟩ := FIACCP.exists_mul_sq_eq hpi hK hvK hvC
  have hJ : ∀ y, (∀ x, x * v = 0 → x * y = 0) → c * y = 0 → y ∈ Ring.jacobson R :=
    fun y hvy hcy => mem_jacobson_of_kills hpi hK
      (fun x hx => by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        rw [mul_assoc, hcy, mul_zero])
      fun x hx => hvy x (hvK x hx)
  have hvtv := H c v t hc hcv hvvt hJ
  have hcz : c * (v * t) = c := by
    have h := congrArg (c * ·) hvvt
    simpa only [← mul_assoc, hcv] using h
  obtain ⟨s, hs⟩ := (P_95_iff R).mp hpi a (v * t) fun x hx => by
    rw [← mul_assoc, hvK x (haK (mem_leftAnnihilator_singleton.mpr hx)), zero_mul]
  refine ⟨v * t, ?_, ⟨s, hs⟩, fun h0 => hc ?_⟩
  · change v * t * (v * t) = v * t
    rw [← mul_assoc, hvtv]
  · rw [← hcz, h0, mul_zero]

end DartLean.FIIZeroFrame
