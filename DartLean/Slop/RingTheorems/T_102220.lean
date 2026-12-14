module

public import DartLean.Slop.RingTheorems.T_102220.Blocks
public import DartLean.Slop.RingTheorems.T_102220.SocleLocalization

@[expose] public section

/-! # Left principal left dual rings are left CS

The radical quotient splits into simple blocks. In a block, a lift of a regular element
of the quotient acts bijectively on the socle, so that the action extends to the classical
quotient. The annihilator of an ideal gives a projection on its socle. A regular lift lets
that projection extend to a summand containing the original ideal essentially.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_102220 : P_66.left R ∧ P_91.left R → P_110.left R := by
  rintro ⟨h66, hd⟩
  let : IsPrincipalIdealRing R := h66
  exact T102220.leftCS_of_simple_radical_quotients (isLeftDualRing_iff.mp hd)
    (fun _ _ _ hd hA => by
      let := hA
      exact PrincipalDualCS.leftCS_of_simple_quotient hd)

theorem T_102220_right : P_66.right R ∧ P_91.right R → P_110.right R :=
  T_102220 (R := Rᵐᵒᵖ)

end DartLean
