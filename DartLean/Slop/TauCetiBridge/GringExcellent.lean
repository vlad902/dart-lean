module

public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.TauCetiBridge.Catenary
public import TauCeti.RingTheory.RegularLocalRing.Excellent

@[expose] public section

/-! # Bridges between TauCeti and DART notions of J-2, G-ring, quasi-excellent and excellent

* `isJ2_iff`: TauCeti's `Excellence.IsJ2` (Noetherian and every finite-type algebra has open
  regular locus) is "Noetherian and DART's `IsJ2`"; DART's `IsJ2` omits Noetherian.
* `isGrothendieckRing_iff_isGRing`: DART's `IsGrothendieckRing` is exactly TauCeti's
  `Excellence.IsGRing`.  Both quantify regular formal fibres, DART's over all finite extensions of
  the residue field and TauCeti's over finite purely inseparable ones (with
  `GeometricallyRegular.isRegularRing_tensorProduct_of_finite` supplying the rest).
* `P_135_iff_isQuasiExcellentRing`, `P_136_iff_isExcellentRing`: the literal conjunctions used by
  `P_135` and `P_136` are TauCeti's quasi-excellent and excellent rings; the universally catenary
  half goes through `isUniversallyCatenary_iff`.
-/

universe u

namespace DartLean

open scoped TensorProduct

/-- TauCeti's J-2 is "Noetherian and DART's J-2".  DART's `IsJ2` states the closedness of the
singular locus without a Noetherian hypothesis; TauCeti's bundles `IsNoetherianRing` and states
openness of the regular locus. -/
theorem isJ2_iff (R : Type u) [CommRing R] :
    TauCeti.Excellence.IsJ2 R ↔ IsNoetherianRing R ∧ IsJ2 R := by
  constructor
  · intro h
    refine ⟨h.isNoetherianRing, fun A _ _ hft => ?_⟩
    have hA := h.forall_isOpen_regularLocus A hft
    rw [regularLocus_eq_tauCeti]
    exact hA.isClosed_compl
  · rintro ⟨hN, hJ⟩
    refine TauCeti.Excellence.isJ2_iff.mpr ⟨hN, fun A _ _ hft => ?_⟩
    have hA := hJ A hft
    rw [← regularLocus_eq_tauCeti]
    simpa using hA.isOpen_compl

/-- Geometric regularity of a formal fibre `κ(q) ⊗[A] Â` is regularity of `L ⊗[A] Â` for every
finite extension `L` of `κ(q)`.  This is the point where DART's "all finite `L`" formulation and
TauCeti's "finite purely inseparable `L`" formulation meet: the former clearly implies the latter,
and `GeometricallyRegular.isRegularRing_tensorProduct_of_finite` gives the converse. -/
theorem geometricallyRegular_fiber_iff {A : Type u} [CommRing A] [IsLocalRing A]
    (q : Ideal A) [q.IsPrime] :
    TauCeti.Excellence.GeometricallyRegular q.ResidueField (q.Fiber (localCompletion A)) ↔
      ∀ (L : Type u) [Field L] [Algebra q.ResidueField L], Module.Finite q.ResidueField L →
        letI : Algebra A L :=
          ((algebraMap q.ResidueField L).comp (algebraMap A q.ResidueField)).toAlgebra
        IsRegularRing (L ⊗[A] localCompletion A) := by
  constructor
  · intro hGR L _ _ hL
    let : Algebra A L :=
      ((algebraMap q.ResidueField L).comp (algebraMap A q.ResidueField)).toAlgebra
    have : IsScalarTower A q.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
    have hreg : IsRegularRing (L ⊗[q.ResidueField] (q.Fiber (localCompletion A))) :=
      hGR.isRegularRing_tensorProduct_of_finite L
    let := hreg
    exact IsRegularRing.of_ringEquiv
      (Algebra.TensorProduct.cancelBaseChange A q.ResidueField L L
        (localCompletion A)).toRingEquiv
  · intro h
    refine ⟨?_, fun L _ _ _ _ => ?_⟩
    · -- Noetherianity of the fibre, from the trivial residue-field extension.
      have halg : ((algebraMap q.ResidueField q.ResidueField).comp
          (algebraMap A q.ResidueField)).toAlgebra
          = (inferInstance : Algebra A q.ResidueField) := by
        refine Algebra.algebra_ext _ _ (fun a => rfl)
      have hreg := h q.ResidueField
        (inferInstance : Module.Finite q.ResidueField q.ResidueField)
      rw [halg] at hreg
      exact hreg.toIsNoetherian
    · -- Every finite purely inseparable extension is a finite extension.
      let : Algebra A L :=
        ((algebraMap q.ResidueField L).comp (algebraMap A q.ResidueField)).toAlgebra
      have : IsScalarTower A q.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
      have hreg : IsRegularRing (L ⊗[A] localCompletion A) := h L ‹Module.Finite _ L›
      let := hreg
      exact IsRegularRing.of_ringEquiv
        (Algebra.TensorProduct.cancelBaseChange A q.ResidueField L L
          (localCompletion A)).symm.toRingEquiv

/-- DART's Grothendieck ring is TauCeti's G-ring. -/
theorem isGrothendieckRing_iff_isGRing (R : Type u) [CommRing R] :
    IsGrothendieckRing R ↔ TauCeti.Excellence.IsGRing R := by
  constructor
  · rintro ⟨hN, hff⟩
    refine TauCeti.Excellence.isGRing_iff.mpr ⟨hN, fun p _ q _ => ?_⟩
    exact (geometricallyRegular_fiber_iff (A := Localization.AtPrime p) q).mpr (hff p q)
  · intro hG
    obtain ⟨hN, hgr⟩ := TauCeti.Excellence.isGRing_iff.mp hG
    refine ⟨hN, fun p _ => ?_⟩
    intro q _
    exact (geometricallyRegular_fiber_iff (A := Localization.AtPrime p) q).mp (hgr p q)

/-- `P_135`'s literal body — Grothendieck and J-2 — is TauCeti's quasi-excellent ring. -/
theorem P_135_iff_isQuasiExcellentRing (R : Type u) [CommRing R] :
    (IsGrothendieckRing R ∧ IsJ2 R) ↔ TauCeti.Excellence.IsQuasiExcellentRing R := by
  constructor
  · rintro ⟨hG, hJ⟩
    exact TauCeti.Excellence.isQuasiExcellentRing_iff.mpr
      ⟨(isGrothendieckRing_iff_isGRing R).mp hG, (isJ2_iff R).mpr ⟨hG.1, hJ⟩⟩
  · intro hQ
    obtain ⟨hG, hJ⟩ := TauCeti.Excellence.isQuasiExcellentRing_iff.mp hQ
    exact ⟨(isGrothendieckRing_iff_isGRing R).mpr hG, ((isJ2_iff R).mp hJ).2⟩

/-- `P_136`'s literal body — Grothendieck, J-2 and universally catenary — is TauCeti's excellent
ring. -/
theorem P_136_iff_isExcellentRing (R : Type u) [CommRing R] :
    ((IsGrothendieckRing R ∧ IsJ2 R) ∧ IsUniversallyCatenaryRing R) ↔
      TauCeti.Excellence.IsExcellentRing R := by
  constructor
  · rintro ⟨⟨hG, hJ⟩, hC⟩
    exact TauCeti.Excellence.isExcellentRing_iff.mpr
      ⟨(P_135_iff_isQuasiExcellentRing R).mp ⟨hG, hJ⟩,
        (isUniversallyCatenary_iff R).mpr ⟨hG.1, hC⟩⟩
  · intro hE
    obtain ⟨hQ, hC⟩ := TauCeti.Excellence.isExcellentRing_iff.mp hE
    exact ⟨(P_135_iff_isQuasiExcellentRing R).mpr hQ,
      ((isUniversallyCatenary_iff R).mp hC).2⟩

end DartLean
