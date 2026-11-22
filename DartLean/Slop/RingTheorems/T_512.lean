module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_127.Def
public import DartLean.RingProperties.P_160.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

@[expose] public section

universe u

namespace DartLean

section Comm

variable {R : Type u} [CommRing R]

/-- `T_512` over `[CommRing R]`, with Mathlib's `ringKrullDim`.

**Proof.** `¬ IsField R` comes from `ringKrullDim_eq_one_iff_of_isLocalRing_isDomain` (a field has
`ringKrullDim = 0`, not `1`). `Ring.DimensionLEOne R` unpacks straight from
`ringKrullDim R = 1` via `Ring.krullDimLE_one_iff_of_noZeroDivisors`. Together with `IsNoetherianRing R`
(collapsing the `.left`/`.right` disjunction using commutativity) and `IsIntegrallyClosed R`, this
assembles `IsDedekindDomain R` via `isDedekindDomain_iff`, and Mathlib's
`IsDiscreteValuationRing.TFAE` (Noetherian local domain, not a field: DVR ↔ Dedekind domain)
finishes it. -/
theorem T_512_comm :
    (P_1 R ∧ P_23 R ∧ (P_64.left R ∨ P_64.right R) ∧ P_127 R ∧ ringKrullDim R = 1) →
      P_160 R := by
  rintro ⟨hcomm, hloc, hnoeth, hnorm, hd⟩
  obtain ⟨hcomm', hdom, hic⟩ := hnorm
  have hdom' : IsDomain R := hdom
  have hloc' : IsLocalRing R := hloc
  have hnoeth' : IsNoetherianRing R :=
    hnoeth.elim id (fun h => (RingProperty.left_iff_right_of_isMulCommutative
      (P := P_64) hcomm).mpr h)
  have hnf : ¬ IsField R :=
    (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hd).1
  have hdim1 : Ring.DimensionLEOne R :=
    ⟨fun hp0 hpp => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
      (Ring.krullDimLE_iff.mpr hd.le) _ hp0 hpp⟩
  have hded : IsDedekindDomain R :=
    (isDedekindDomain_iff R (FractionRing R)).mpr
      ⟨hdom', hnoeth', hdim1, (isIntegrallyClosed_iff (FractionRing R)).mp hic⟩
  have hdvr : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R hnf).out 3 1).mp hded
  exact ⟨inferInstance, hdom', hdvr⟩

end Comm

section Ring

variable {R : Type u} [Ring R]

/-- DART `LOG_000512`: *"ring is commutative AND ring is local AND ring is Noetherian on the
left or right AND ring is normal domain AND has Krull dimension (classical) 1 `===>` ring is
discrete valuation ring."*

Stated over `[Ring R]` with `ringClassicalKrullDim`, DART's classical Krull dimension. The ring is
commutative by `P_1`; there `ringClassicalKrullDim` is Mathlib's `ringKrullDim`
(`ringClassicalKrullDim_eq_ringKrullDim`), which reduces this to `T_512_comm`. -/
@[dart_ring_theorem]
theorem T_512 : (P_1 R ∧ P_23 R ∧ (P_64.left R ∨ P_64.right R) ∧ P_127 R ∧
      ringClassicalKrullDim R = 1) → P_160 R := by
  rintro ⟨hcomm, hloc, hnoeth, hnorm, hd⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact T_512_comm
    ⟨hcomm, hloc, hnoeth, hnorm, (ringClassicalKrullDim_eq_ringKrullDim R).symm.trans hd⟩

end Ring

end DartLean
