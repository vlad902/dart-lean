module

public import DartLean.Slop.Divisibility.BezoutACCPCompressible
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_64.Meta

@[expose] public section

namespace DartLean

open BezoutACCP

/-! # Left Bézout and right Noetherian ⟹ compressible -/

/-- **T_101348**. A left Bézout, right Noetherian ring is compressible.

**Proof** (`BezoutACCP.p144`, `DartLean/Slop/Divisibility/BezoutACCPCompressible.lean`).  Right
Noetherian gives ACC on principal right ideals, and every quotient `R ⧸ I` is right Noetherian,
hence Dedekind-finite (checked in `Rᵐᵒᵖ ⧸ I.op` via `MP_4_P_64`, then transported back,
`QuotientsDedekindFinite.of_op`).  The rest is the argument of `T_101342`: local units in
`T = ReR`, an idempotent left identity `g` of `T` from right ACCP, then `g` central by left
Bézout, and `Z(eRe) = e Z(R) e`.

**Citation.** No published source is known. -/
@[dart_ring_theorem]
theorem T_101348 {R : Type*} [Ring R] :
    P_67.left R ∧ P_64.right R → P_144 R := by
  rintro ⟨h67, h64⟩
  have : IsBezout R := h67
  have : IsNoetherianRing Rᵐᵒᵖ := h64
  have : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := inferInstance
  refine p144 (QuotientsDedekindFinite.of_op (QuotientsDedekindFinite.of_quotient fun I hI => ?_))
  have : IsNoetherianRing I.ringCon.Quotient := MP_4_P_64 I hI h64
  infer_instance

/-- The opposite-ring form of `T_101348`. -/
theorem T_101348_right {R : Type*} [Ring R] :
    P_67.right R ∧ P_64.left R → P_144 R :=
  fun ⟨h67, h64⟩ => (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_101348 (R := Rᵐᵒᵖ) ⟨h67, (RingProperty.left_iff_right_op R).mp h64⟩)

end DartLean
