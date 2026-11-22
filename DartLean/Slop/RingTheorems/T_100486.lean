module

public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

namespace DartLean

namespace T100486

/-- A commutative Artinian reduced ring is regular: every localization at a prime is an Artinian
reduced local ring, hence a field. -/
theorem isRegularRing_of_isArtinianRing_of_isReduced (R : Type u) [CommRing R] [IsArtinianRing R]
    [IsReduced R] : IsRegularRing R := by
  refine ⟨fun p _ => ?_⟩
  have : IsReduced (Localization.AtPrime p) :=
    isReduced_localizationPreserves p.primeCompl (Localization.AtPrime p) inferInstance
  exact ExcellenceRulesBasic.isRegularLocalRing_of_isField
    (IsArtinianRing.isField_of_isReduced_of_isLocalRing _)

end T100486

open T100486

/-- **T_100486** (not a DaRT `LOG` id; the proposed row is `T_100486/LOG.yaml`): *"ring is
commutative AND ring is semisimple `<==>` ring is regular AND ring is Artinian on the left and
right."*

**Source.** H. Matsumura, *Commutative Ring Theory*, Theorem 14.3 and its proof (a
zero-dimensional regular local ring "is just a field by another name") together with the
definition of a regular ring (§19, p. 157); a commutative semisimple ring is a finite product of
fields (Wedderburn–Artin), all of whose localizations are fields.

**Proof here.** `⟹`: a commutative semisimple ring is Artinian and reduced, so each `R_p` is an
Artinian reduced local ring, i.e. a field, a regular local ring of dimension `0`. `⟸`: a regular
ring is commutative (`P_116` is `commutative_only`) and reduced (its localizations are domains), and
an Artinian reduced commutative ring is semisimple.

**Strengthening.** The original row is the bare `⟹` "semisimple ⟹ regular"; the `⟸` holds
too. Commutativity is added to the left-hand side: `P_5` is not `commutative_only` and `P_116`
is (a noncommutative semisimple ring is not regular). -/
@[dart_ring_theorem]
theorem T_100486 {R : Type u} [Ring R] :
    P_1 R ∧ P_5 R ↔ P_116 R ∧ P_63.left R ∧ P_63.right R := by
  constructor
  · rintro ⟨hc, h5⟩
    have hc' : IsMulCommutative R := hc
    let _ : CommRing R := IsMulCommutative.instCommRing
    have : IsSemisimpleRing R := h5
    have : IsArtinianRing R := inferInstance
    have : IsReduced R := inferInstance
    have hA : P_63.left R := (inferInstance : IsArtinianRing R)
    exact ⟨⟨hc', isRegularRing_of_isArtinianRing_of_isReduced R⟩, hA,
      P_63.well_defined (RingEquiv.toOpposite R) hA⟩
  · rintro ⟨⟨hc, hreg⟩, hA, -⟩
    have hc' : IsMulCommutative R := hc
    let _ : CommRing R := IsMulCommutative.instCommRing
    have : IsRegularRing R := hreg
    have : IsArtinianRing R := hA
    have : IsReduced R := TauCeti.IsRegularRing.isReduced
    exact ⟨hc', IsArtinianRing.isSemisimpleRing_of_isReduced R⟩

end DartLean
