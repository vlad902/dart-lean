module

public import DartLean.Slop.FPF.LeftPIRFPF

@[expose] public section

universe u

namespace DartLean

/-! # `T_101224` — left principal ideal ring ∧ right serial ⟹ FPF on both sides

"ring is principal ideal ring on the left AND ring is serial on the right ===> ring is finitely
pseudo-Frobenius on the left and right"

**Proof** (`LeftPIRFPF.fpf_of_P_77_right`, which gives FPF on both sides).  A left PIR that is right serial is right Bezout (`T_100568`), hence right CS (`T_101216`)
and right coherent (`T_101213`), so (Johnson's decomposition, `LeftPIRCoherent.exists_decomposition`)
it is a finite product of prime left PIRs and rings Artinian on both sides; every factor is again
a left PIR and right serial, and FPF passes to finite products.
* **Artinian factor**: a left PIR that is right serial and left Artinian is quasi-Frobenius
  (`T_100200`, mirrored), and QF rings are FPF on both sides (`T_256`).
* **Prime, not Artinian**: it is serial and Noetherian on both sides (Tuganbaev, *Semidistributive
  Modules and Rings*, Thm 11.75, mirrored), so it has complete orthogonal local idempotents `eₖ`
  with `eₖR`, `Reₖ` uniserial, and right multiplication by `0 ≠ y ∈ eᵢReₖ` is injective on `Reᵢ`
  (Puninski, *Serial Rings*, §7).  For `eᵢ ≠ 0`, write the left ideal `Σₖ R yₖ` (`0 ≠ yₖ ∈ eᵢReₖ`)
  as `Rx`; then `x eₖ = cₖ yₖ`, `yₖ = dₖ x` and `eᵢdₖcₗ = δₖₗ eᵢ`, so the `cₖeᵢdₖ` are as many
  orthogonal nonzero idempotents in `ReᵢR` as there are `eₖ`, and a uniform-dimension count makes
  them sum to `1`: `eᵢ` is full.  The corner `eᵢReᵢ` is a Noetherian two-sided chain domain, so
  every nonzero element is `u pᵏ = pᵏ v` (Puninski, Lemma 7.16); it is bounded and hence FPF
  (`ChainDomainFPF`), FPF ascends along full corners (Faith–Page, *FPF Ring Theory*, LMS LN 88,
  1984, 1.2D), and a semiperfect semiprime left FPF ring is right FPF (`T_101221`); this gives
  the right half.

The argument recovers, without Jategaonkar's theorem `R ≅ Mₙ(D)`, the structure "matrix rings
over local Noetherian chain domains and QF rings".  Citation: none found.  DaRT's publications and
the held texts of Faith–Page (Ch. 1, 4, 5: Theorem 5.7 characterizes Noetherian CFPF rings, a
different statement), Faticoni (FPF rings I, 1985), Jategaonkar (LNM 123) and Tuganbaev (1998)
were searched; the rule is this project's.
-/

variable {R : Type u} [Ring R]

/-- **T_101224** (matching `T_101224/LOG.yaml`, side codes `2:66 ∧ 3:77 ⟹ 1:79`): *a left
principal ideal ring that is right serial is FPF on both sides.* -/
@[dart_ring_theorem]
theorem T_101224 : P_66.left R ∧ P_77.right R → P_79.left R ∧ P_79.right R :=
  fun ⟨h66, h77⟩ => LeftPIRFPF.fpf_of_P_77_right h66 h77

/-- Mirror of `T_101224`: *a right principal ideal ring that is left serial is FPF on both
sides.* -/
theorem T_101224_mirror : P_66.right R ∧ P_77.left R → P_79.left R ∧ P_79.right R :=
  fun ⟨h66, h77⟩ =>
    have h := T_101224 (R := Rᵐᵒᵖ) ⟨h66, P_77.well_defined (RingEquiv.opOp R) h77⟩
    ⟨P_79.well_defined (RingEquiv.opOp R).symm h.2, h.1⟩

end DartLean
