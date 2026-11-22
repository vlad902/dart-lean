module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_115.Def
public import DartLean.RingProperties.P_116.Def
public import MathlibPRs.PR29802.RingTheory.RegularLocalRing.Localization

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_318 : P_115 R ↔ P_23 R ∧ P_116 R := by
  dsimp [P_115, P_23, P_116]
  constructor
  · rintro ⟨hcomm, hreg⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have := hreg
    refine ⟨hreg.toIsLocalRing, hcomm, ?_⟩
    -- "Regular local ⟹ regular" (every localization is again regular local), via the
    -- Auslander–Buchsbaum–Serre criterion (`MathlibPRs.PR29802`, imported into `DartLean.lean`).
    exact isRegularRing_of_isRegularLocalRing R
  · rintro ⟨hloc, hcomm, hreg16⟩
    refine ⟨hcomm, ?_⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have : IsLocalRing R := hloc
    have := hreg16
    exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing R

end DartLean
