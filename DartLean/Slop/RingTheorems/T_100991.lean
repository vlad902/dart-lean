module

public import DartLean.Slop.QuasiFrobenius.KaschACCPHelpers
public import DartLean.Slop.RingTheorems.T_117
public import DartLean.Slop.Socle.VRingRightNonsingularHelpers

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100991` — right Kasch ∧ right CS ∧ left ACCP ⟹ semiperfect ∧ left Kasch

**Citation.**  None: this project's own proof.  It is a positive partial answer to the question
of Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003), after Corollary 7.32 ("is a right CS,
right Kasch ring semiperfect?"); without left ACCP the answer is no (the Faith–Menal ring
`RING_56` is right uniform, right Kasch and not semilocal).

**Proof** (all steps in `DartLean/Slop/QuasiFrobenius/KaschACCPHelpers.lean`, applied to `Rᵐᵒᵖ`, where the
hypotheses become left Kasch, left CS and ACC on principal *right* ideals).
1. ACCP gives orthogonal finiteness (`T_117`), so `1 = ∑ eᵢ` with `eᵢ` orthogonal primitive.
2. CS makes each `R eᵢ` uniform, so it holds at most one minimal left ideal.
3. `KaschACCP.isSemiperfectRing_and_P_81_right`: ACCP makes `eᵢReᵢ` act on the
   minimal left ideal `Kᵢ ⊆ R eᵢ` through a division ring (the chain `cⁿ kᵢ` of `corner_inv`);
   `Tᵢ = {y | Kᵢ R y eᵢ = 0}` is a maximal left ideal; Kasch and a support argument make
   "type of `Kᵢ` ↦ type of `R ⧸ Tᵢ`" an injective, hence bijective, self-map of the finite set of
   types; so every `R eⱼ` has a `Kⱼ`, every `eᵢ` is a local idempotent, `Kᵢ J = 0`, and `R` is
   semiperfect and Kasch on the other side.
-/

variable {R : Type u} [Ring R]

/-- **T_100991** (side codes `3:81 ∧ 3:110 ∧ 2:88 ⟹ 0:25 ∧ 2:81`): *right Kasch ∧ right CS ∧ ACC on
principal left ideals ⟹ semiperfect ∧ left Kasch.* -/
@[dart_ring_theorem]
theorem T_100991 : P_81.right R ∧ P_110.right R ∧ P_88.left R → P_25 R ∧ P_81.left R :=
  fun ⟨h81, h110, h88⟩ => by
    obtain ⟨hsp, hK⟩ := KaschACCP.isSemiperfectRing_and_P_81_right (R := Rᵐᵒᵖ) h81
      (VRingRightNonsingular.acc_op_of_P_88_left h88) (P_39.symmetric (T_117_of_left h88))
      (KaschACCP.uniqueAtom_of_isCSRing (isCSRing_of_P_110 h110))
    exact ⟨P_25.well_defined (RingEquiv.opOp R).symm
        (P_25.symmetric (KaschACCP.P_25_of_isSemiperfectRing hsp)),
      P_81.well_defined (RingEquiv.opOp R).symm hK⟩

/-- **T_100991, mirror** (side codes `2:81 ∧ 2:110 ∧ 3:88 ⟹ 0:25 ∧ 3:81`). -/
theorem T_100991_right : P_81.left R ∧ P_110.left R ∧ P_88.right R → P_25 R ∧ P_81.right R :=
  fun ⟨h81, h110, h88⟩ => by
    obtain ⟨h25, hK⟩ := T_100991 (R := Rᵐᵒᵖ) ⟨P_81.well_defined (RingEquiv.opOp R) h81,
      P_110.well_defined (RingEquiv.opOp R) h110, h88⟩
    exact ⟨P_25.well_defined (RingEquiv.opOp R).symm (P_25.symmetric h25), hK⟩

end DartLean
