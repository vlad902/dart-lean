module

public import DartLean.Slop.CSContinuous.SemiregularCSQuotient
public import DartLean.Slop.FPF.FPFOppositeCS
public import DartLean.Slop.Regular.CentralProperInfiniteness
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

/-! # Semiregular FPF rings with opposite CS have stable range one

The radical quotient is regular and CS on the original CS side. If it is directly
infinite, Goodearl's decomposition gives a nonzero central properly infinite
idempotent. Its lift violates the FPF trace obstruction on the opposite side.
The quotient is thus unit-regular, and stable range one lifts modulo the radical.

The regular-ring ingredients are Goodearl, *Von Neumann Regular Rings*, Theorems 9.17,
10.16 and 13.17. No published source for the implication is known; the proof is this
project's own.
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- A semiregular right FPF left CS ring has stable range one. -/
theorem T_101456_mirror : P_50 R ∧ P_79.right R ∧ P_110.left R → P_27 R := by
  rintro ⟨h50, hFPF, h110⟩
  have hCS := isCSRing_of_P_110 h110
  have hCSq := isCSRing_quotient_jacobson_of_isSemiregularRing hCS (isSemiregularRing_of_p50 h50)
  have hreg := h50.2
  have hdf : IsDedekindFiniteMonoid (R ⧸ Ring.jacobson R) := by
    by_contra h
    obtain ⟨d, hd, hcent, hd0, hpi⟩ := CuntzRegular.exists_central_pInf_of_not_dedekindFinite hreg hCSq h
    let q := Ideal.Quotient.mk (Ring.jacobson R)
    obtain ⟨r, hr⟩ : ∃ r, q r = d := Ideal.Quotient.mk_surjective d
    obtain ⟨c, hc, hcd⟩ := h50.1 r (by rw [hr]; exact hd)
    have heq : q c = d := hcd.trans hr
    exact FPFOppositeCS.false_of_central_pInf hFPF hCS q hc (heq ▸ hd0) (heq ▸ hcent)
      (CuntzRegular.pInf_of_quotient_jacobson hc (heq ▸ hpi))
  exact isStableRange1_of_quotient_jacobson
    (isStableRange1_of_isUnitRegular (isUnitRegular_of_isVonNeumannRegular_of_isCSRing hreg hCSq hdf))

/-- A semiregular left FPF right CS ring has stable range one. -/
@[dart_ring_theorem]
theorem T_101456 : P_50 R ∧ P_79.left R ∧ P_110.right R → P_27 R :=
  fun ⟨h50, hFPF, hCS⟩ => (P_27.symmetric_iff R).mpr
    (T_101456_mirror (R := Rᵐᵒᵖ)
      ⟨P_50.symmetric h50, P_79.well_defined (RingEquiv.opOp R) hFPF, hCS⟩)

end DartLean
