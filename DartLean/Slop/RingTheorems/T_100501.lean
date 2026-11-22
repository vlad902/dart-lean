module

public import DartLean.Slop.Distributive.QRingRefutations
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_175.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100501` — a co-Hopfian ring (on either side) is not a ?-ring

**Citation:** none found (own argument, lemma (L1)).

Proof (`QRing.exists_regular_mem_maximal`): all `ann p`, `0 ≠ p ∈ P`, lie in one maximal ideal
`M₀`; an element `x` of a second maximal ideal with `x ∉ M₀` is a non-zero-divisor (if `x y = 0`
then `y ∈ P`, and `y ≠ 0` would put `x ∈ ann y ⊆ M₀`) and is not a unit.

**Strengthening.** DaRT's row has co-Hopfian on both sides (side `1`); one side suffices (side
`4`).  Only "commutative, `P ≠ 0` prime below every prime with a chain of ideals below it, not
local" is used — arithmeticity and the h-local clause are not. -/

variable {R : Type u} [Ring R]

/-- **T_100501** (DaRT side codes `4 ⟹ ¬0`): a left or right co-Hopfian ring is not a ?-ring. -/
@[dart_ring_theorem]
theorem T_100501 : P_83.left R ∨ P_83.right R → ¬ P_175 R := by
  rintro h ⟨hcomm, -, ⟨P, hP0, hP, hmin, hch, -, -⟩, hnl⟩
  have hl : P_83.left R := h.elim id (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨N, hN, x, hxN, hreg⟩ := QRing.exists_regular_mem_maximal hP hmin hch hP0 hnl
  have hu : IsUnit x := hl x fun y hy => hreg y (by rw [mul_comm]; exact hy)
  exact hN.ne_top (Ideal.eq_top_of_isUnit_mem _ hxN hu)

end DartLean
