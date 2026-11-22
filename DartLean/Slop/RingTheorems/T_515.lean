module

public import DartLean.RingProperties.P_111.Def
public import DartLean.RingProperties.P_54.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.Zero

@[expose] public section

universe u

namespace DartLean

section Comm

variable {R : Type u} [CommRing R]

/-- `T_515` over `[CommRing R]`, with Mathlib's `ringKrullDim`.

**Proof.** `IsDedekindDomain` carries `Ring.DimensionLEOne R`, which gives the Mathlib instance
`Ring.KrullDimLE 1 R`, so `ringKrullDim R ≤ 1`. For the converse inequality, mimic
`IsDiscreteValuationRing.ringKrullDim_eq_one`: if `ringKrullDim R < 1` then (via
`ENat.WithBot.lt_add_one_iff`) `Ring.KrullDimLE 0 R`, which for a domain forces `IsField R`
(`Ring.KrullDimLE.isField_of_isDomain`) — contradicting `¬ P_54 R`. -/
theorem T_515_comm : (P_111 R ∧ ¬ P_54 R) → ringKrullDim R = 1 := by
  rintro ⟨⟨hcomm, hded⟩, hnf⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDedekindDomain R := hded
  refine eq_of_le_of_not_lt (Ring.krullDimLE_iff.mp inferInstance) fun h => ?_
  have hkd0 : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (ENat.WithBot.lt_add_one_iff.mp h)
  exact hnf (@Ring.KrullDimLE.isField_of_isDomain R _ hkd0 _)

end Comm

section Ring

variable {R : Type u} [Ring R]

/-- DART `LOG_000515`: *"ring is Dedekind domain AND ring is not field `===>` has Krull
dimension (classical) 1."*

Stated over `[Ring R]` with `ringClassicalKrullDim`, DART's classical Krull dimension. The ring is
commutative by `P_111`'s first component (a Dedekind domain is commutative); there
`ringClassicalKrullDim` is Mathlib's `ringKrullDim` (`ringClassicalKrullDim_eq_ringKrullDim`), which
reduces this to `T_515_comm`. -/
@[dart_ring_theorem]
theorem T_515 : (P_111 R ∧ ¬ P_54 R) → ringClassicalKrullDim R = 1 := by
  intro h
  let : CommRing R := @IsMulCommutative.instCommRing R _ h.1.1
  exact (ringClassicalKrullDim_eq_ringKrullDim R).trans (T_515_comm h)

end Ring

end DartLean
