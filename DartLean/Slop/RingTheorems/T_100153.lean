module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_119.PowerSeriesAssembly
public import DartLean.Slop.RingTheorems.T_326
public import DartLean.Slop.CommutativeAlgebra.FaithfullyFlatIntegrallyClosed
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import DartLean.Slop.RingProperties.P_133.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100153` — a Noetherian analytically normal local ring is a normal domain

**Citation** (`T_100153/CITE.yaml`): M. Nagata, *Local Rings*, Interscience (1962), Section 37
(definition of analytically normal, p. 135), via (18.4): a Noetherian local ring whose completion
is a normal ring is itself normal.

**Strengthening.**  T_100153 concludes *normal* (`P_118`).  The proof gives the stronger *normal
domain* (`P_127`): the completion `R^` is local and normal, hence an integrally closed domain,
and both properties descend along the faithfully flat map `R → R^`
(`isDomain_isIntegrallyClosed_of_faithfullyFlat`).  `T_100153` concludes `P_127`;
`T_100153_normal` is the literal entry (`P_127 ⟹ P_118` is `T_326`).  Only left Noetherianity is
used (the ring is commutative, so the two sides agree anyway).  Noetherianity itself is needed:
`P_119` follows DaRT in not requiring it, and T_100153's reviewer note gives a non-Noetherian
counterexample. -/

variable {R : Type u} [Ring R]

/-- **`T_100153`** (T_100153, strengthened to a normal *domain*): a Noetherian analytically normal
(local) ring is an integrally closed domain. -/
@[dart_ring_theorem]
theorem T_100153 :
    P_119 R ∧ P_64.left R → P_127 R :=
  fun ⟨h119, h64⟩ => by
  obtain ⟨hcomm, hloc, hnorm⟩ := h119
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := h64
  have : IsDomain (localCompletion R) := hnorm.isDomain_of_isLocalRing
  have : IsIntegrallyClosed (localCompletion R) := hnorm.isIntegrallyClosed_of_isLocalRing
  have : Module.FaithfullyFlat R (localCompletion R) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨hd, hic⟩ := isDomain_isIntegrallyClosed_of_faithfullyFlat (A := R) (B := localCompletion R)
  exact ⟨hcomm, hd, hic⟩

/-- The literal T_100153 row: a Noetherian (both sides) analytically normal ring is normal. -/
theorem T_100153_normal (h119 : P_119 R) (h64 : P_64.left R ∧ P_64.right R) : P_118 R :=
  (T_326.mp (T_100153 ⟨h119, h64.1⟩)).2

end DartLean
