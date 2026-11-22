module

public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.Dimension.RatliffFlatDescent
public import DartLean.Slop.Dimension.CatenaryLocal
public import DartLean.Slop.RingProperties.P_119.PowerSeriesAssembly
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

universe u

open scoped TensorProduct

namespace DartLean

/-! # `T_100810` — normal ∧ Grothendieck ⟹ universally catenary

**Proof.**  Universal catenarity is local (`isUniversallyCatenaryRing_of_localization_atPrime`),
so fix a prime `𝔭` and let `A = R_𝔭`: a Noetherian local integrally closed domain whose formal
fibres are geometrically regular (the definition of a G-ring).  `A → Â` is flat with regular, in
particular normal, fibres `κ(q) ⊗_A Â`, so `Â` is normal
(`IsNormalRing.of_flat_of_normal_fibers_of_isNoetherianRing`; H. Matsumura, *Commutative Ring Theory*, Cambridge Stud. Adv. Math. 8 (1986), Cor. of Thm 23.9;
also Thm 32.2(ii)).  A normal local ring is a domain, and a Noetherian local ring with domain
completion is universally catenary (Ratliff; Matsumura, Thms 31.6(iv)/31.7:
`RatliffUC.isUniversallyCatenaryRing_of_isDomain_localCompletion`).

**Citation** (`T_100810/CITE.yaml`): The Stacks Project, More on Algebra, Lemma 111.6(2),
[Tag 0C2F](https://stacks.math.columbia.edu/tag/0C2F) (after W. Heinzer, C. Rotthaus, S. Wiegand,
*Catenary local rings with geometrically normal formal fibers*, in *Algebra, Arithmetic and
Geometry with Applications* (West Lafayette, 2000), Springer, 2004, 497–510, Cor. 2.3): a
Noetherian local ring with geometrically normal formal fibres that is unibranch (for example
normal) is universally catenary.  Applied to each `R_𝔭`, with locality of universal catenarity. -/

namespace NormalGRingUC

/-- **The completion of a normal local G-domain is a domain** (indeed normal): `A → Â` is flat with
geometrically regular fibres. -/
theorem isDomain_localCompletion (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A] (h : HasGeometricallyRegularFormalFibers A) :
    IsDomain (localCompletion A) := by
  have hnormA : IsNormalRing A := isNormalRing_of_isIntegrallyClosed A
  have : Module.FaithfullyFlat A (localCompletion A) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hnorm : IsNormalRing (localCompletion A) := by
    refine IsNormalRing.of_flat_of_normal_fibers_of_isNoetherianRing hnormA fun q hq => ?_
    have h2 := h q q.ResidueField inferInstance
    have key : ((algebraMap q.ResidueField q.ResidueField).comp
        (algebraMap A q.ResidueField)).toAlgebra = (inferInstance : Algebra A q.ResidueField) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [key] at h2
    exact IsRegularRing.isNormalRing _
  exact IsNormalRing.isDomain_of_isLocalRing hnorm

/-- **A normal local G-ring is universally catenary** (the normal case of Stacks 0C2F). -/
@[stacks 0C2F "normal case, with geometrically regular formal fibres"]
theorem isUniversallyCatenaryRing_of_isLocalRing (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (h : HasGeometricallyRegularFormalFibers A) : IsUniversallyCatenaryRing A := by
  have := isDomain_localCompletion A h
  exact RatliffUC.isUniversallyCatenaryRing_of_isDomain_localCompletion A

/-- **A normal G-ring is universally catenary.** -/
theorem isUniversallyCatenaryRing {R : Type u} [CommRing R]
    (hN : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (hG : IsGrothendieckRing R) : IsUniversallyCatenaryRing R := by
  have : IsNoetherianRing R := hG.1
  refine isUniversallyCatenaryRing_of_localization_atPrime fun 𝔭 _ => ?_
  obtain ⟨_, _⟩ := hN 𝔭
  exact isUniversallyCatenaryRing_of_isLocalRing _ (hG.2 𝔭)

end NormalGRingUC

variable {R : Type u} [Ring R]

/-- **T_100810** (matching `T_100810/LOG.yaml`, side codes `0:118 ∧ 0:133 ⟹ 0:132`):
*normal ∧ Grothendieck ⟹ universally catenary.* -/
@[dart_ring_theorem]
theorem T_100810 : P_118 R ∧ P_133 R → P_132 R := by
  rintro ⟨⟨hc, hN⟩, ⟨_, hG⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, NormalGRingUC.isUniversallyCatenaryRing hN hG⟩

end DartLean
