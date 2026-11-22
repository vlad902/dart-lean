module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.Dimension.RatliffFlatDescent
public import DartLean.Slop.RingProperties.P_119.PowerSeriesAssembly

@[expose] public section

universe u

namespace DartLean

/-! # `T_100718` — commutative ∧ Noetherian ∧ analytically normal ⟹ universally catenary

**Proof.**  `A` is a Noetherian local ring whose completion `Â` is a normal ring.  `Â` is local,
so its localization at its maximal ideal, i.e. `Â` itself, is a normal domain
(`IsNormalRing.isDomain_of_isLocalRing`).  A Noetherian local ring with domain completion is
universally catenary (`RatliffUC.isUniversallyCatenaryRing_of_isDomain_localCompletion`, the
domain case of Ratliff's theorem: H. Matsumura, *Commutative Ring Theory*, Cambridge Stud. Adv.
Math. 8 (1986), Theorems 31.5 and 31.6(iv); L. J. Ratliff, Jr., *On quasi-unmixed local domains,
the altitude formula, and the chain condition for prime ideals II*, Amer. J. Math. 92 (1970)
99–144).

**Statement vs. entry.**  Same as the entry; `commutative` is listed explicitly although `P_119`
already implies it. -/

namespace AnalyticallyNormalUC

variable {A : Type u} [CommRing A]

/-- **Ratliff (special case)**: a Noetherian local ring with normal completion is universally
catenary. -/
theorem isUniversallyCatenaryRing [IsLocalRing A] [IsNoetherianRing A]
    (h : IsNormalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A)) :
    IsUniversallyCatenaryRing A := by
  have : IsDomain (localCompletion A) := IsNormalRing.isDomain_of_isLocalRing h
  exact RatliffUC.isUniversallyCatenaryRing_of_isDomain_localCompletion A

end AnalyticallyNormalUC

variable {R : Type u} [Ring R]

/-- **T_100718** (matching `T_100718/LOG.yaml`, side codes `0:1 ∧ 2:64 ∧ 0:119 ⟹ 0:132`):
*commutative ∧ Noetherian ∧ analytically normal ⟹ universally catenary.* -/
@[dart_ring_theorem]
theorem T_100718 : P_1 R ∧ P_64.left R ∧ P_119 R → P_132 R := by
  rintro ⟨_, hN, ⟨hc, hloc, hnorm⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hN
  exact ⟨hc, AnalyticallyNormalUC.isUniversallyCatenaryRing hnorm⟩

end DartLean
