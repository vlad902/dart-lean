module

public import DartLean.Slop.Divisibility.LeftPIRCoherent
public import DartLean.Slop.NewMetaProperties.MP_100001
public import DartLean.Slop.RingTheorems.T_231
public import DartLean.Slop.RingTheorems.T_256

@[expose] public section

/-! # Left principal ideal rings that are left FPF are right simple-injective

Johnson's primary decomposition (Jategaonkar, *Left Principal Ideal Rings*,
Lecture Notes in Mathematics 123, Chapter II, Theorems 4.1–4.3) reduces the
extension problem to primary factors with nonzero right socle. Such factors
are left Artinian. Each factor is left FPF, so Faith–Page (*FPF Ring Theory*,
§2, as formalized in `T_231`) gives left self-injectivity. Each active factor
is therefore quasi-Frobenius and right simple-injective.

This is a direct proof from the cited structure theorems; no published source for the
final implication is known.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- A left principal ideal ring that is left FPF is right simple-injective. -/
@[dart_ring_theorem]
theorem T_101790 : P_66.left R ∧ P_79.{u}.left R → P_107.right R := by
  rintro ⟨hPIR, hFPF⟩
  let : IsPrincipalIdealRing R := hPIR
  refine PIRSocleFactor.P_107_right_of_factors fun ι _ T _ φ i _ _ _ _ _ hart _ => ?_
  have hFPFi : P_79.{u}.left (R ⧸ T i) :=
    LeftPIRCoherent.left_of_pi MP_100001_P_79 (P_79.well_defined φ hFPF) i
  have hI := T_231 ⟨hFPFi, T256.p22_of_isArtinianRing hart, T256.p25_of_isArtinianRing hart⟩
  let : IsArtinianRing (R ⧸ T i) := hart
  have hN : IsNoetherianRing (R ⧸ T i) := inferInstance
  have hQF : P_19 (R ⧸ T i) := ⟨hN, hI⟩
  exact P_107_left_of_P_80_left (R := (R ⧸ T i)ᵐᵒᵖ) (P_19.symmetric hQF).2

/-- The opposite-ring version. -/
theorem T_101790_mirror : P_66.right R ∧ P_79.{u}.right R → P_107.left R := by
  intro h
  exact (RingProperty.left_iff_right_op R).mpr (T_101790 (R := Rᵐᵒᵖ) h)

end DartLean
