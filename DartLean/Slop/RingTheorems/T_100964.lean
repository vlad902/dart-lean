module

public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.Distributive.UniserialNoetherian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100964` — right chain ∧ semiprime ∧ left co-Hopfian ⟹ right co-Hopfian

**Citation.**  None: this project's own elementary proof.  The informal argument this rule came with goes through R. Mazurek,
*Remarks on zero-divisors in chain rings*, Arch. Math. (1989), doi:10.1007/BF01198349,
Props. 1 and 2(i) (the right zero divisors form an ideal `S`, and `J` lies in every nonzero ideal
of a semiprime right chain ring); the proof below needs neither.

**Proof.**  Write `RC` for the elementwise right chain condition: for all `a, b`, `a ∈ bR` or
`b ∈ aR`.  Let `x` have `r(x) = 0` and suppose `x` is not a unit.  Then `x ≠ 0` (as `R ≠ 0`), and
left co-Hopficity gives `d ≠ 0` with `d x = 0`.  We show `d r d = 0` for every `r`, so `d = 0` by
semiprimeness, a contradiction.  Apply `RC` to `r d` and `x`.
* If `r d = x t`, then `d r d = (d x) t = 0`.
* If `x = r d t`, apply `RC` to `x` and `t`.  If `x = t c`, then `x c = r d (t c) = r d x = 0`, so
  `c = 0` and `x = 0`.  If `t = x c`, then `x = r (d x) c = 0`.  Either way `x = 0`, impossible.

The zero ring needs no `Nontrivial` assumption: there every element is a unit. -/

namespace ChainCoHopf

open UniserialNoeth

variable {R : Type u} [Ring R]

/-- The core of T_100964, with the elementwise right chain condition: in a semiprime right chain
ring that is left co-Hopfian, every `x` with zero right annihilator is a unit. -/
theorem isUnit_of_rc (hs : P_11 R) (hc : RC R) (h83 : P_83.left R) {x : R}
    (hx : ∀ y, x * y = 0 → y = 0) : IsUnit x := by
  by_contra hu
  cases subsingleton_or_nontrivial R with
  | inl _ => exact hu (isUnit_of_subsingleton x)
  | inr _ =>
  have hx0 : x ≠ 0 := fun h => one_ne_zero (hx 1 (by rw [h, zero_mul]))
  have : ¬ ∀ y : R, y * x = 0 → y = 0 := fun h => hu (h83 x h)
  push Not at this
  obtain ⟨d, hdx, hd0⟩ := this
  refine hd0 (hs d fun r => ?_)
  rcases hc (r * d) x with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [mul_assoc, ht, ← mul_assoc, hdx, zero_mul]
  · exfalso
    apply hx0
    rcases hc x t with ⟨c, hc'⟩ | ⟨c, hc'⟩
    · have hxc : x * c = 0 := by
        calc x * c = r * d * (t * c) := by rw [ht, mul_assoc]
          _ = r * (d * x) := by rw [← hc', mul_assoc]
          _ = 0 := by rw [hdx, mul_zero]
      rw [hc', hx c hxc, mul_zero]
    · calc x = r * d * t := ht
        _ = r * (d * x) * c := by rw [hc']; simp only [mul_assoc]
        _ = 0 := by rw [hdx, mul_zero, zero_mul]

end ChainCoHopf

open ChainCoHopf UniserialNoeth

variable {R : Type u} [Ring R]

/-- **T_100964** (matching `T_100964/LOG.yaml`, side codes `3:76 ∧ 0:11 ∧ 2:83 ⟹ 3:83`). -/
@[dart_ring_theorem]
theorem T_100964 : P_76.right R ∧ P_11 R ∧ P_83.left R → P_83.right R := by
  rintro ⟨h76, hs, h83⟩ x hx
  have hx' : ∀ y : R, x.unop * y = 0 → y = 0 := fun y hy =>
    MulOpposite.op_injective (hx (MulOpposite.op y) (MulOpposite.unop_injective (by simpa using hy)))
  have := isUnit_of_rc hs (rc_of_lc_op (lc_of_P76 h76)) h83 hx'
  simpa using this.op

/-- **T_100964, mirror** (side codes `2:76 ∧ 0:11 ∧ 3:83 ⟹ 2:83`): *left chain ∧ semiprime ∧ right
co-Hopfian ⟹ left co-Hopfian*. -/
theorem T_100964_left : P_76.left R ∧ P_11 R ∧ P_83.right R → P_83.left R := fun ⟨h76, hs, h83⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T_100964 (R := Rᵐᵒᵖ)
    ⟨(RingProperty.left_iff_right_op R).mp h76, P_11.symmetric hs,
      (RingProperty.right_iff_left_op R).mp h83⟩)

end DartLean
