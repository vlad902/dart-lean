module

public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_49.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100670` — Abelian ∧ Zorn ⟹ NI (indeed `N(R) = J(R)`)

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
Zorn (`P_49`) is `I₀` plus `J(R)` nil, so `J ⊆ N(R)`.  Conversely let `a` be nilpotent,
`a ^ n = 0`, and suppose `a ∉ J`.  Then `R a ⊄ J`, so `I₀` gives an idempotent `e ≠ 0` in `R a`,
`e = r a`; it is central because `R` is Abelian.  Put `x = a e` and `y = e r`: then `y x = e`,
`y e = y` and `x ^ n = a ^ n e = 0`.  By induction `y ^ k x ^ k = e` for all `k`, so
`e = y ^ n x ^ n = 0`, a contradiction.  Hence `N(R) = J(R)` (`T_100670_nilpotent_iff`), a
two-sided ideal, and `R` is NI.

`Zorn` cannot be weakened to `I₀`, and
`Abelian` cannot be dropped (`M₂(k)` is Zorn, not NI).
-/

namespace T100670

variable {R : Type u} [Ring R]

/-- **In an Abelian Zorn ring the nilpotent elements are exactly the Jacobson radical.** -/
theorem isNilpotent_iff_mem_jacobson (h40 : P_40 R) (h49 : P_49 R) (a : R) :
    IsNilpotent a ↔ a ∈ Ring.jacobson R := by
  refine ⟨fun ⟨n, hn⟩ => ?_, h49.2 a⟩
  by_contra haJ
  have hnot : ¬ Ideal.span ({a} : Set R) ≤ Ring.jacobson R := fun h =>
    haJ (h (Ideal.mem_span_singleton_self a))
  obtain ⟨e, heI, hidem, he0⟩ := h49.1 _ hnot
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp heI
  have hcen : ∀ z : R, r * a * z = z * (r * a) := h40 _ hidem
  set e := r * a with he
  set x := a * e with hx
  set y := e * r with hy
  have hyx : y * x = e := by
    rw [hy, hx, mul_assoc, ← mul_assoc r, ← he, hidem.eq, hidem.eq]
  have hye : y * e = y := by rw [hy, mul_assoc, ← hcen r, ← mul_assoc, hidem.eq]
  rcases n with _ | m
  · exact he0 (by rw [← mul_one e, ← pow_zero a, hn, mul_zero])
  have hxn : x ^ (m + 1) = 0 := by
    have : ∀ k : ℕ, x ^ (k + 1) = a ^ (k + 1) * e := by
      intro k
      induction k with
      | zero => simp [hx]
      | succ k ih =>
        rw [pow_succ, ih, hx, mul_assoc, ← mul_assoc e a e, hcen a, mul_assoc, hidem.eq,
          ← mul_assoc, ← pow_succ]
    rw [this, hn, zero_mul]
  have hk : ∀ k : ℕ, y ^ (k + 1) * x ^ (k + 1) = e := by
    intro k
    induction k with
    | zero => simpa using hyx
    | succ k ih =>
      have hyke : y ^ (k + 1) * e = y ^ (k + 1) := by rw [pow_succ, mul_assoc, hye]
      calc y ^ (k + 1 + 1) * x ^ (k + 1 + 1) = y ^ (k + 1) * (y * x) * x ^ (k + 1) := by
            rw [pow_succ y (k + 1), pow_succ' x (k + 1)]; simp only [mul_assoc]
        _ = e := by rw [hyx, hyke, ih]
  exact he0 (by rw [← hk m, hxn, mul_zero])

end T100670

open T100670

/-- **T_100670**: an Abelian Zorn ring is NI. -/
@[dart_ring_theorem]
theorem T_100670 {R : Type u} [Ring R] :
    P_40 R ∧ P_49 R → P_33 R :=
  fun ⟨h40, h49⟩ => by
  have key := isNilpotent_iff_mem_jacobson h40 h49
  refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩
  · rw [key] at ha hb ⊢; exact add_mem ha hb
  · rw [key] at ha ⊢; exact (Ring.jacobson R).smul_mem r ha
  · rw [key] at ha ⊢; exact Ideal.mul_mem_right r _ ha

end DartLean
