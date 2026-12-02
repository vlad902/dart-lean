module

public import DartLean.Slop.Divisibility.LeftPIRBezout
public import DartLean.Slop.RingTheorems.T_100045

@[expose] public section

universe u

namespace DartLean

/-! # `T_101223` — semiprime ∧ two-sided Goldie ∧ right Rickart ⟹ left CS

**Proof** (`LeftPIRBezout.P_110_left_of_goldie_of_rightRickart`).  A semiprime left and right
Goldie ring `R` has a semisimple two-sided classical quotient ring `Q` (Goldie).  For a nonzero left
ideal `I`, `Q I = Q e` with `e² = e`, `e = s⁻¹ a`, and `I` is essential in `R ∩ Q e`, which is the
left annihilator of the right ideal `{b ∈ R | e b = 0} = r(a)`.  Right Rickart gives `r(a) = f R`
with `f² = f`, so `R ∩ Q e = l(f R) = R (1 - f)` is a direct summand.  This is the argument of
`GoldieCS.P_110_left_of_goldie_of_cs` with its right-CS hypothesis replaced by the right Rickart
property.

Citation: none found (DaRT's publications and the held texts were searched); the rule is this
project's.
-/

variable {R : Type u} [Ring R]

/-- DaRT's right Rickart (`P_72.right`) is the elementwise `IsRightRickartRing`. -/
theorem isRightRickartRing_of_P_72_right (h : P_72.right R) : IsRightRickartRing R := by
  have h' : IsLeftRickartRing Rᵐᵒᵖ :=
    T_100045Aux.p_72_left_iff_isLeftRickartRing.mp (h : P_72.toPred Rᵐᵒᵖ)
  intro a
  obtain ⟨e, he, hx⟩ := h' (MulOpposite.op a)
  refine ⟨e.unop, show e.unop * e.unop = e.unop by simpa using congrArg MulOpposite.unop he.eq,
    fun x => ?_⟩
  have := hx (MulOpposite.op x)
  constructor
  · intro h0
    have h1 : MulOpposite.op x * MulOpposite.op a = 0 := by
      rw [← MulOpposite.op_mul, h0, MulOpposite.op_zero]
    exact MulOpposite.op_injective (by simpa using this.mp h1)
  · intro h0
    have h1 : MulOpposite.op x * e = MulOpposite.op x :=
      MulOpposite.unop_injective (by simpa using h0)
    exact MulOpposite.op_injective (by simpa using this.mpr h1)

/-- **T_101223** (matching `T_101223/LOG.yaml`, side codes `0:11 ∧ 2:86 ∧ 3:86 ∧ 3:72 ⟹ 2:110`):
*semiprime ∧ left Goldie ∧ right Goldie ∧ right Rickart ⟹ left CS.* -/
@[dart_ring_theorem]
theorem T_101223 : P_11 R ∧ P_86.left R ∧ P_86.right R ∧ P_72.right R → P_110.left R := by
  rintro ⟨h11, h86, h86r, h72⟩
  exact LeftPIRBezout.P_110_left_of_goldie_of_rightRickart h11 h86 h86r
    (isRightRickartRing_of_P_72_right h72)

/-- **T_101223, mirror** (side codes `0:11 ∧ 3:86 ∧ 2:86 ∧ 2:72 ⟹ 3:110`): `T_101223` at `Rᵐᵒᵖ`. -/
theorem T_101223_right : P_11 R ∧ P_86.right R ∧ P_86.left R ∧ P_72.left R → P_110.right R :=
  fun ⟨h11, h86r, h86, h72⟩ ↦
    T_101223 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_11).mp h11, h86r,
      P_86.well_defined (RingEquiv.opOp R) h86, P_72.well_defined (RingEquiv.opOp R) h72⟩

end DartLean
