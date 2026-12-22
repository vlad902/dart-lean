module

public import DartLean.RingProperties.P_160.Def
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.RingTheorems.T_100327

@[expose] public section

/-! # `LOG_000649`: discrete valuation rings are Goldman domains -/

namespace DartLean

@[dart_ring_theorem]
theorem T_649 {R : Type*} [Ring R] (h : P_160 R) : P_145 R := by
  obtain ⟨hc, hd, hv⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  let : IsDomain R := hd
  let : IsDiscreteValuationRing R := hv
  have hpid : P_65.left R := ⟨hd, inferInstance⟩
  have hsemi : P_24 R := (T_96 (show IsLocalRing R from inferInstance)).1
  exact (T_100327_2 ⟨hc, ⟨hpid, RingProperty.right_of_isMulCommutative hc hpid⟩, hsemi⟩).2

end DartLean
