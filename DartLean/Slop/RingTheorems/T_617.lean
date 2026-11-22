module

public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingTheorems.T_37

@[expose] public section

universe u

namespace DartLean

/-! # `T_617` — a reduced right P-injective ring is strongly regular

DART `LOG_000617`: *"ring is reduced AND ring is principally injective on the right ===> ring is
strongly regular"* (`CITE_000729`: W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Example 5.7, p. 98).  Side code `3` is transcribed
literally as `.right`; the left-handed form `P_12_of_P_10_of_P_95_left` holds too, so the rule
is in fact side-independent.

Proof (left form): in a reduced ring `l(a²) = l(a)` (`y a a = 0 ⟹ a (y a) = 0 ⟹ (y a)² = 0`),
so left P-injectivity gives `a ∈ r(l(a)) = r(l(a²)) = a²R`, i.e. `a = a² c` — strong regularity
(`T_37_strongly_regular_iff`). -/

variable {R : Type u} [Ring R]

/-- Reduced ∧ left P-injective ⟹ strongly regular. -/
theorem P_12_of_P_10_of_P_95_left (hred : P_10 R) (hp : P_95.left R) : P_12 R := by
  have : IsReduced R := hred
  refine T_37_strongly_regular_iff.mp fun a => ?_
  obtain ⟨c, hc⟩ := (P_95_iff R).mp hp (a ^ 2) a fun y hy => by
    have h1 : y * a * a = 0 := by rw [mul_assoc, ← sq, hy]
    have h2 : a * (y * a) = 0 := DartLean.IsReduced.mul_eq_zero_comm this h1
    have h3 : (y * a) ^ 2 = 0 := by rw [sq, mul_assoc, h2, mul_zero]
    exact IsReduced.eq_zero _ ⟨2, h3⟩
  exact ⟨c, hc⟩

/-- DART `LOG_000617`: *reduced ∧ right P-injective ⟹ strongly regular*. -/
@[dart_ring_theorem]
theorem T_617 : P_10 R ∧ P_95.right R → P_12 R := fun ⟨hred, hp⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_12).mpr
    (P_12_of_P_10_of_P_95_left (R := Rᵐᵒᵖ) (P_10.symmetric hred) hp)

end DartLean
