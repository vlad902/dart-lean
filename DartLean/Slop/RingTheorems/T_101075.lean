module

public import DartLean.Slop.CommutativeAlgebra.GoldmanMoriDimension
public import DartLean.Slop.Dimension.CatenaryLowDim

@[expose] public section

universe u

namespace DartLean

/-! # `T_101075` — Goldman domain ∧ Mori domain ⟹ catenary

**Citation.**  None (`citation: []`).

**Proof.**  A Goldman Mori domain has Krull dimension `≤ 1` (`GoldmanMori.ringKrullDim_le_one`,
`GoldmanMori.eq_of_le_of_isMaximal`, see `DartLean.Slop.CommutativeAlgebra.GoldmanMoriDimension`),
and a ring of Krull dimension `≤ 1` is catenary (`isCatenaryOrder_of_ringKrullDim_le_one`).
-/

variable {R : Type u} [Ring R]

/-- **T_101075** (matching `T_101075/LOG.yaml`, `0:145 ∧ 0:122 ⟹ 0:131`): *a Goldman domain that is
a Mori domain is catenary.* -/
@[dart_ring_theorem]
theorem T_101075 : P_145 R ∧ P_122 R → P_131 R := by
  rintro ⟨h145, ⟨hc, hd, hwf⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hd
  obtain ⟨u, hu, hdvd⟩ := exists_forall_dvd_pow_of_P_145 h145
  exact ⟨hc, isCatenaryOrder_of_ringKrullDim_le_one R (GoldmanMori.ringKrullDim_le_one hu
    (fun P hP hP0 => mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hP hP0) hwf)⟩

end DartLean
