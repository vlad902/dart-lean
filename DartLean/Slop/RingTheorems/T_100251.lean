module

public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.Dimension.AlmostDedekindDimOne
public import Mathlib.RingTheory.LocalProperties.Semilocal
public import DartLean.Slop.RingProperties.P_153.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100251` — a semilocal almost Dedekind domain is a principal ideal domain

**Citation** (`T_100251/CITE.yaml`): R. Gilmer, *Multiplicative Ideal Theory*, Queen's Papers in
Pure and Applied Math. 90 (1992), Corollary 37.4.

**Statement vs entry:** same.  Proof: a commutative semilocal ring has finitely many maximal
ideals; a field is a PID; otherwise every localization at a maximal ideal is a DVR, hence a PID,
and Mathlib's `isPrincipalIdealRing_of_isPrincipalIdealRing_isLocalization_maximal` (a semilocal
domain that is locally a PID is a PID) finishes.  Both sides by commutativity. -/

variable {R : Type u} [Ring R]

/-- **T_100251**: semilocal ∧ almost Dedekind domain ⟹ principal ideal domain (both sides). -/
@[dart_ring_theorem]
theorem T_100251 : P_24 R ∧ P_153 R → P_65.left R ∧ P_65.right R := by
  rintro ⟨h24, h153⟩
  dsimp only [P_153, SymmetricRingProperty.coe_apply] at h153
  obtain ⟨hcomm, hdom, hcase⟩ := h153
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hleft : P_65.left R := by
    refine ⟨hdom, ?_⟩
    rcases hcase with hf | hloc
    · let _ : Field R := hf.toField
      infer_instance
    · have hfin := AlmostDedekindDim.finite_maximal_of_P_24 (A := R) h24
      have : Finite (MaximalSpectrum R) := by
        have := hfin.to_subtype
        exact Finite.of_injective
          (fun m : MaximalSpectrum R => (⟨m.asIdeal, m.isMaximal⟩ : {I : Ideal R | I.IsMaximal}))
          fun m n h => MaximalSpectrum.ext (congrArg Subtype.val h)
      refine isPrincipalIdealRing_of_isPrincipalIdealRing_isLocalization_maximal
        (fun P _ => Localization.AtPrime P) fun P hP => ?_
      have : IsDomain (Localization.AtPrime P) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors _ P.primeCompl_le_nonZeroDivisors
      have := hloc P hP
      infer_instance
  exact ⟨hleft, RingProperty.right_of_isMulCommutative hcomm hleft⟩

end DartLean
