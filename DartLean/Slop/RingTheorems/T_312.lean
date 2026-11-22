module

public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_68.Def
public import DartLean.RingProperties.P_114.Def

import Mathlib.RingTheory.Bezout

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_312 : P_1 R ∧ P_65.left R ↔ (P_68.left R ∧ P_68.right R) ∧ P_1 R ∧ P_114 R := by
  dsimp [P_1, P_65, P_68, P_114]
  constructor
  · rintro ⟨hc, hdom, hpir⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hbez : IsBezout R := IsBezout.of_isPrincipalIdealRing R
    have hufm : UniqueFactorizationMonoid R := (IsBezout.tfae.out 2 3).mp hpir
    have h68 : P_68.left R := ⟨hdom, hbez⟩
    exact ⟨⟨h68, RingProperty.right_of_isMulCommutative hc h68⟩, hc, hc, hdom, hufm⟩
  · rintro ⟨⟨⟨hdom, hbez⟩, -⟩, hc, hc', hdom', hufm⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hpir : IsPrincipalIdealRing R := (IsBezout.tfae.out 2 3).mpr hufm
    exact ⟨hc, hdom, hpir⟩

end DartLean
