module

public import DartLean.Slop.RingTheorems.T_100809
public import DartLean.Slop.RingProperties.P_110.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100816` — primary ∧ left CS ⟹ subdirectly irreducible

**Proof** (`PrimarySerialSI.p178_of_p28_of_p110`).  A primary ring `R` is semiprimary, so `1`
splits into finitely many orthogonal primitive idempotents `eᵢ`.  In a left CS ring each `R eᵢ`
(`eᵢ` primitive) is a uniform left ideal, so it contains at most one minimal left ideal.  The core
`PrimarySerialSI.p178_of_sum` of T_100809 then shows that a fixed nonzero `v₀` of a minimal left ideal
lies in every nonzero two-sided ideal: every nonzero two-sided ideal `T` contains a minimal left
ideal `R k` with `k R eᵢ ≠ 0` for every `i` (fullness, from `R ⧸ J` simple and `J` nilpotent), and
inside each uniform `R eᵢ` the two minimal left ideals `R v₀ eᵢ` and `R k r eᵢ` coincide.

Left CS and left serial are independent among primary rings, so this rule and T_100809 are
independent.  The rule is uncited.
-/

variable {R : Type u} [Ring R]

/-- **T_100816** (matching `T_100816/LOG.yaml`, side codes `0:28 ∧ 2:110 ⟹ 0:178`): *a primary left
CS ring is subdirectly irreducible.* -/
@[dart_ring_theorem]
theorem T_100816 : P_28 R ∧ P_110.{u}.left R → P_178 R := fun ⟨h28, h110⟩ =>
  PrimarySerialSI.p178_of_p28_of_p110 h28 h110

/-- **T_100816, mirror** (side codes `0:28 ∧ 3:110 ⟹ 0:178`): `T_100816` at `Rᵐᵒᵖ`. -/
theorem T_100816_right : P_28 R ∧ P_110.{u}.right R → P_178 R := fun ⟨h28, h110⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_178).mpr
    (T_100816 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_28).mp h28, h110⟩)

end DartLean
