module

public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_111.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_313 : P_1 R ∧ (P_65.left R ∨ P_65.right R) → P_111 R := by
  rintro ⟨hc, hdomOr⟩
  dsimp [P_1] at hc
  have hdomL : P_65.left R :=
    hdomOr.elim id fun h => (RingProperty.left_iff_right_of_isMulCommutative hc).mpr h
  dsimp [P_65] at hdomL
  obtain ⟨hdom, hpir⟩ := hdomL
  dsimp [P_111]
  refine ⟨hc, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have := hdom
  have := hpir
  exact IsPrincipalIdealRing.isDedekindDomain R

end DartLean
