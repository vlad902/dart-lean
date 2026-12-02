module

public import DartLean.Slop.Divisibility.BezoutACCPCompressible
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_51.Meta
public import DartLean.Slop.RingTheorems.T_100180
public import DartLean.RingTheorems.T_107
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

namespace DartLean

open BezoutACCP

/-! # Left Bézout, right ACCP and PI ⟹ compressible -/

/-- **T_101342**. A left Bézout ring with ACC on principal right ideals satisfying a polynomial
identity is compressible.

**Proof** (`BezoutACCP.p144`, `DartLean/Slop/Divisibility/BezoutACCPCompressible.lean`).  Every
proper quotient `R ⧸ I` is PI (`MP_4_P_51`), hence stably finite (`T_100180`) and
Dedekind-finite (`T_107`).  For an idempotent `e` and `T = ReR`: Dedekind-finiteness of `R ⧸ T`
gives left local units in `T` (`exists_left_identity_of_dedekind`); right ACCP turns iterated
local units into idempotents, and an idempotent `g ∈ T` with `gR` maximal is a left identity of
`T`; so `(1 - g)Rg = 0`, left Bézout and Dedekind-finiteness of `R` give `gR(1 - g) = 0`, `g` is
central, `e g = e`, and `Z(eRe) = e Z(R) e`.

**Citation.** No published source is known. -/
@[dart_ring_theorem]
theorem T_101342 {R : Type*} [Ring R] :
    P_67.left R ∧ P_88.right R ∧ P_51 R → P_144 R := by
  rintro ⟨h67, h88, h51⟩
  have : IsBezout R := h67
  have : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := h88
  exact p144 (QuotientsDedekindFinite.of_quotient fun I hI =>
    T_107 (T_100180 (MP_4_P_51 I hI h51)))

/-- The opposite-ring form of `T_101342`. -/
theorem T_101342_right {R : Type*} [Ring R] :
    P_67.right R ∧ P_88.left R ∧ P_51 R → P_144 R :=
  fun ⟨h67, h88, h51⟩ => (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_101342 (R := Rᵐᵒᵖ) ⟨h67, (RingProperty.left_iff_right_op R).mp h88, P_51.symmetric h51⟩)

end DartLean
