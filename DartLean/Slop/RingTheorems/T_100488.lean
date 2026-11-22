module

public import DartLean.RingProperties.P_115.Def
public import DartLean.Slop.CommutativeAlgebra.NormalAscent
public import DartLean.Slop.RingProperties.P_119.PowerSeriesAssembly
public import TauCeti.RingTheory.AdicCompletion.LocalRing

@[expose] public section

universe u

namespace DartLean

/-- **T_100488** (not a DaRT `LOG` id; the proposed row is `T_100488/LOG.yaml`): *"ring is regular
local `===>` ring is analytically normal."*

**Source.** H. Matsumura, *Commutative Ring Theory*, Theorem 19.4 ("a regular ring is normal")
together with the remark in the proof of Theorem 19.5, p. 157 ("a Noetherian local ring is regular
if and only if its completion is regular"). Matsumura's "normal" is the localization-wise notion,
which is `IsNormalRing`.

**Proof here.** The `𝔪`-adic completion of a regular local ring is regular local
(Stacks 07NY, a TauCeti instance), hence an integrally closed domain
(`IsRegularLocalRing.isIntegrallyClosed`, via regular ⟹ UFD), hence a normal ring.

**On the definition of `P_119`.** `P_119` follows DaRT literally and has no Noetherian clause
(see its docstring). Here that changes nothing: a regular local ring is Noetherian, and the
completion is the usual one. Statement identical to the entry. -/
@[dart_ring_theorem]
theorem T_100488 {R : Type u} [Ring R] : P_115 R → P_119 R := by
  rintro ⟨hc, hreg⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsRegularLocalRing R := hreg
  refine ⟨hc, inferInstance, ?_⟩
  have : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    isDomain_of_isRegularLocalRing _
  have : IsIntegrallyClosed (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
    IsRegularLocalRing.isIntegrallyClosed _
  exact isNormalRing_of_isIntegrallyClosed _

end DartLean
