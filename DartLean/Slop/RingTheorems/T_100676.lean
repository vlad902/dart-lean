module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_83.Def

import Mathlib.Tactic.LinearCombination

@[expose] public section

universe u

namespace DartLean

/-! # `T_100676` — commutative ∧ Rickart ∧ co-Hopfian ⟹ von Neumann regular

**Proof.**  Elementary; no literature source known.  `R` commutative, every
annihilator `ann(a)` a direct summand, every non-zero-divisor a unit.
1. `1 = e + f` with `e ∈ ann(a)`, `f` in a complement `p`; for `r ∈ ann(a)`, `r f ∈ ann(a) ∩ p = 0`,
   so `r = r e`; in particular `e² = e` and `ann(a) = eR`.
2. `a + e` is a non-zero-divisor: `y (a + e) = 0` gives (times `e`) `y e = 0`, then `y a = 0`, so
   `y = y e = 0`.  Hence `a + e` is a unit, `(a + e) v = 1`.
3. `(a + e)(1 - e) = a`, so `a v a = a (1 - e) = a`.

Commutativity is needed: the upper triangular `2 × 2` matrices over a field are Artinian (so
co-Hopfian) and hereditary (so Rickart on both sides) but not von Neumann regular.  The converse
holds as well (VNR ⟹ Rickart ∧ co-Hopfian), so for commutative rings Rickart ∧ co-Hopfian ⟺ VNR.
-/

variable {R : Type u} [Ring R]

/-- **T_100676** (matching `T_100676/LOG.yaml`, side codes `0:1 ∧ 2:72 ∧ 2:83 ⟹ 0:14`):
*a commutative Rickart co-Hopfian ring is von Neumann regular.* -/
@[dart_ring_theorem]
theorem T_100676 : P_1 R ∧ P_72.left R ∧ P_83.left R → P_14 R := by
  rintro ⟨hc, h72, h83⟩
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  intro a
  obtain ⟨p, hp⟩ := h72 a
  have hmemK : ∀ y : R, y ∈ LinearMap.ker (LinearMap.mulRight R a) ↔ y * a = 0 := fun y => by
    simp
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp
    (hp.sup_eq_top ▸ Submodule.mem_top : (1 : R) ∈ LinearMap.ker (LinearMap.mulRight R a) ⊔ p)
  have hea : e * a = 0 := (hmemK e).mp he
  have hre : ∀ r : R, r * a = 0 → r = r * e := by
    intro r hr
    have hrf : r * f ∈ LinearMap.ker (LinearMap.mulRight R a) ⊓ p := by
      refine ⟨(hmemK _).mpr ?_, p.smul_mem r hf⟩
      linear_combination f * hr
    rw [hp.inf_eq_bot, Submodule.mem_bot] at hrf
    linear_combination (-r) * hef + hrf
  have hee : e * e = e := ((hre e hea).symm)
  have hunit : IsUnit (a + e) := by
    refine h83 _ fun y hy => ?_
    have hye : y * e = 0 := by linear_combination e * hy - y * hea - y * hee
    have hya : y * a = 0 := by linear_combination hy - hye
    rw [hre y hya, hye]
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  refine ⟨v, ?_⟩
  linear_combination (1 - a * v) * hea - a * (1 - e) * hv - a * v * hee

end DartLean
