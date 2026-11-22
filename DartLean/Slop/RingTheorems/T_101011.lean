module

public import DartLean.Slop.Distributive.DistributivePiRegularHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101011` — π-regular ∧ left distributive ⟹ symmetric

**Proof** (`DistribPiReg.P_36_of_P_46_of_P_104_left`).  A left distributive ring is Abelian
(Stephenson's graph argument, `P_40_of_distrib`).  For π-regular `R`, `aⁿ y aⁿ = aⁿ` makes
`e = aⁿ y = y aⁿ` a central idempotent, so on each Pierce stalk `R ⧸ I_𝔪` (`𝔪` a maximal ideal
of the centre) the image of `a` is a unit or nilpotent.  The stalk is left distributive, hence
(Stephenson's criterion) its principal left ideals form a chain: it is a left chain ring with nil
radical.  Such a ring is symmetric (`DistribPiReg.ChainNil.P_36`: a Hölder-type argument gives
`x y = w y x` with `w` a unit whenever both products are nonzero, and a descent shows
reversibility).  Symmetry is a universal Horn condition and the stalks separate points
(compactness of the Boolean spectrum), so `R` is symmetric.

This contains the local rule "left chain ∧ nil radical ⟹ symmetric"
(`DistribPiReg.P_36_of_P_76_left_of_P_22`), since a left chain ring with nil radical is π-regular
and left distributive.

No citation: this project's own proof.  Searched Tuganbaev,
*Rings Close to Regular* (2002) §32 (Pierce stalks of distributive exchange rings) and the
distributive-ring papers held; none states it.
-/

variable {R : Type u} [Ring R]

/-- **T_101011** (matching `T_101011/LOG.yaml`, side codes `0 ∧ 2 ⟹ 0`): *π-regular ∧ left
distributive ⟹ symmetric*. -/
@[dart_ring_theorem]
theorem T_101011 : P_46 R ∧ P_104.left R → P_36 R := fun ⟨h46, hd⟩ =>
  DistribPiReg.P_36_of_P_46_of_P_104_left h46 hd

/-- **T_101011, mirror** (side codes `0 ∧ 3 ⟹ 0`). -/
theorem T_101011_right : P_46 R ∧ P_104.right R → P_36 R := fun ⟨h46, hd⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_36).mpr
    (T_101011 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_46).mp h46, hd⟩)

end DartLean
