module

public import DartLean.Slop.RingTheorems.T_100562.DistributiveBezoutHelpers
public import DartLean.Slop.RingTheorems.T_100282

@[expose] public section

universe u

namespace DartLean

/-! # `T_100562` — left distributive ∧ right Bezout ⟹ right Ore

`T_100562/LOG.yaml`: "ring is distributive on the left AND ring is Bezout on the right ===> ring is
Ore ring on the right".  Right distributivity, used below, follows: left distributive ⟹ left
quasi-duo (`T_100232`, mirrored), and right Bezout ∧ left quasi-duo ⟹ right distributive
(`T_100282`).

**Proof** (this project's own; no literature source found: Tuganbaev, *Semidistributive Modules
and Rings*, Kluwer 1998, proves the Ore condition for distributive rings only under annihilator
chain conditions (9.28, 9.31) or when the non-regular elements form one completely prime ideal
(9.30(2), 9.38); Brungs 1976, Marks 2019 (annelidan distributive Bezout rings) were also checked).
Stated left-handed in `DistributiveBezoutHelpers`.

1. *Completely prime ideal of zero-divisors* (`exists_isCPSet_of_mul_eq_zero'`).  In a right
   distributive ring, every left zero-divisor `x` (`x z = 0`, `z ≠ 0`) lies in a completely prime
   ideal `L_M` consisting of left zero-divisors: take a maximal right ideal `M ⊇ r(z)` (two-sided
   and completely prime), `K = {x | x t = 0, t ∉ M}` and `L_M = {x | x y ∈ K for some y ∉ K}`;
   Stephenson's criterion makes `R/K` right uniform, which makes `L_M` a completely prime ideal.
   Applied to `Rᵒᵖ` (left distributivity), the right zero-divisors are covered the same way.  So
   every non-regular element lies in a completely prime ideal omitting all regular elements.
2. *Ore.*  For `s` regular and `a`, Stephenson gives `aα = sγ`, `sβ = aq` (`α + β = 1`); right
   Bezout gives `αR + qR = gR`, so `ag ∈ sR`.  If `g` were not regular, then `g ∈ P` for a
   completely prime `P ∌ s`, so `α, q ∈ P`, `sβ = aq ∈ P`, `β ∈ P` and `1 = α + β ∈ P`.
-/

variable {R : Type u} [Ring R]

/-- **T_100562, left-handed mirror** (`2:104 ∧ 3:104 ∧ 2:67 ⟹ 2:94`). -/
theorem T_100562_left : P_104.left R ∧ P_104.right R ∧ P_67.left R → P_94.left R := by
  rintro ⟨hl, hr, hb⟩
  refine DistributiveBezout.P_94_left_of_cover hl hb fun g s hg hs => ?_
  rw [mem_nonZeroDivisors_iff, not_and_or] at hg
  rw [mem_nonZeroDivisors_iff] at hs
  push Not at hg
  rcases hg with ⟨t, hgt, ht⟩ | ⟨t, htg, ht⟩
  · obtain ⟨P, hP, hgP, hz⟩ := DistributiveBezout.exists_isCPSet_of_mul_eq_zero' hr ht hgt
    refine ⟨P, hP, hgP, fun hsP => ?_⟩
    obtain ⟨y, hy, e⟩ := hz s hsP
    exact hy (hs.1 y e)
  · obtain ⟨P, hP, hgP, hz⟩ := DistributiveBezout.exists_isCPSet_of_mul_eq_zero hl ht htg
    refine ⟨P, hP, hgP, fun hsP => ?_⟩
    obtain ⟨y, hy, e⟩ := hz s hsP
    exact hy (hs.2 y e)

/-- **T_100562** (matching `T_100562/LOG.yaml`, `2:104 ∧ 3:67 ⟹ 3:94`): *a left distributive,
right Bezout ring is right Ore.* -/
@[dart_ring_theorem]
theorem T_100562 : P_104.left R ∧ P_67.right R → P_94.right R :=
  fun ⟨hl, hb⟩ =>
    have hr : P_104.right R :=
      (T_100282 ⟨hb, DistributiveQuasiDuo.P_96_left_of_P_104_left hl⟩).1
    T_100562_left (R := Rᵐᵒᵖ) ⟨hr, RingProperty.right_op_of_left R hl, hb⟩

end DartLean
