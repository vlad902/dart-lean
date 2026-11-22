module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.RingProperties.P_136.Def
public import DartLean.Slop.RingTheorems.T_100099
public import DartLean.Slop.Completion.HenselianGRingCompletion
public import DartLean.Slop.Dimension.CatenaryDimOne
public import DartLean.Slop.Excellence.GRingFiniteType
public import DartLean.Slop.Dimension.RatliffFlatDescent
public import DartLean.Slop.RingProperties.P_150.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100719` — commutative ∧ Henselian local ∧ G-ring ⟹ excellent

**Proof.**  `A` is a Noetherian Henselian local G-ring.

* *Quasi-excellent*: a semilocal G-ring is J-2 (`T_100099_of_P_133_of_P_24`, formalized).
* *Universally catenary*: it suffices that `A ⧸ p` is universally catenary for every minimal
  prime `p` (`isUniversallyCatenaryRing_of_forall_minimalPrimes`).  `D = A ⧸ p` is a Henselian
  local domain with geometrically regular formal fibres, so `D̂` is a domain
  (`HenselianUC.isDomain_localCompletion`: the normalization `D'` is finite by Rees, local because
  `D` is Henselian, and `D' ⊗_D D̂` is normal by the fibre criterion and local), and a Noetherian
  local ring with domain completion is universally catenary
  (`RatliffUC.isUniversallyCatenaryRing_of_isDomain_localCompletion`; H. Matsumura, *Commutative
  Ring Theory* (1986), Theorems 31.5 and 31.6(iv)).  Locality of `D'` is
  `HenselianUC.isLocalRing_of_finite_of_henselianLocalRing`, via Mathlib's étale splitting of
  finite fibres (Stacks 00UJ) and Henselian sections of étale algebras.

This project's own argument (no citable statement was found).

**Statement vs. entry.**  Same as the entry; `commutative` is listed explicitly although `P_150`
already implies it. -/

namespace HenselianGRingUC

variable {A : Type u} [CommRing A]

/-- **A Henselian local G-ring is universally catenary.** -/
theorem isUniversallyCatenaryRing [HenselianLocalRing A] (hG : IsGrothendieckRing A) :
    IsUniversallyCatenaryRing A := by
  have : IsNoetherianRing A := hG.1
  have hA := hG.hasGeometricallyRegularFormalFibers
  refine isUniversallyCatenaryRing_of_forall_minimalPrimes fun p hp => ?_
  have : p.IsPrime := hp.1.1
  have : HenselianLocalRing (A ⧸ p) := henselianLocalRing_quotient p this.ne_top
  have hD : HasGeometricallyRegularFormalFibers (A ⧸ p) := hA.quotient p
  have : IsDomain (localCompletion (A ⧸ p)) := HenselianUC.isDomain_localCompletion (A ⧸ p) hD
  exact RatliffUC.isUniversallyCatenaryRing_of_isDomain_localCompletion (A ⧸ p)

end HenselianGRingUC

variable {R : Type u} [Ring R]

/-- **T_100719** (matching `T_100719/LOG.yaml`, side codes `0:1 ∧ 0:150 ∧ 0:133 ⟹ 0:136`):
*commutative ∧ Henselian local ∧ G-ring ⟹ excellent.* -/
@[dart_ring_theorem]
theorem T_100719 : P_1 R ∧ P_150 R ∧ P_133 R → P_136 R := by
  rintro ⟨_, ⟨hc, hhens⟩, h133⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have h24 : P_24 R := SemilocalRefute.P_24_of_isLocalRing R
  obtain ⟨hc', hG, hJ2⟩ := T_100099_of_P_133_of_P_24 ⟨h133, h24⟩
  exact ⟨hc, ⟨hG, hJ2⟩, HenselianGRingUC.isUniversallyCatenaryRing hG⟩

end DartLean
