module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace DartLean

/-- `PROP_000105`, "uniform": DART states it as "all nonzero right ideals essential",
i.e. `R` is a uniform module over itself.

Two deliberate deviations from DART's literal wording:

* **Side.** Per this project's left-handed convention we use Mathlib's
  `Ideal R` (`= Submodule R R`, the *left*-ideal lattice) rather than flipping to
  `Rᵐᵒᵖ`. DART records `symmetric = false` for this property, so this is a plain
  `RingProperty` (uniformity really can differ on the two sides).

* **Essential-ness.** `IdealFilter.IsUniform` is an unrelated notion. We use the standard elementary characterization:
  a module `M` is uniform iff every nonzero submodule is essential iff any two
  nonzero submodules meet nontrivially. Specialized to `M = R` this is
  `∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥`.

`Nontrivial R` is conjoined because a uniform module is required to be nonzero (the
zero ring satisfies the pairwise condition vacuously — every ideal is `⊥` — but is not
uniform). This matches how other "nonzero"-flavored properties here exclude the zero
ring, e.g. `IsDomain`, which bundles `Nontrivial`. -/
@[dart_property]
def P_105 : RingProperty where
  toPred R := Nontrivial R ∧ ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥
  well_defined {R S} _ _ φ h := by
    obtain ⟨hnt, h⟩ := h
    have := hnt
    have e := φ.idealComapOrderIso
    have hbot : ∀ K : Ideal S, e K = ⊥ ↔ K = ⊥ := fun K => by
      rw [← e.map_bot]
      exact e.injective.eq_iff
    refine ⟨φ.symm.toEquiv.nontrivial, fun I J hI hJ hIJ => ?_⟩
    refine h (e I) (e J) (fun hc => hI ((hbot I).mp hc)) (fun hc => hJ ((hbot J).mp hc)) ?_
    rw [← map_inf, (hbot _).mpr hIJ]

section

universe v w

theorem P_105_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P_105 : RingProperty).left R) : (P_105 : RingProperty).left S := by
  obtain ⟨hnt, h⟩ := h
  have := hnt
  have e := φ.idealComapOrderIso
  have hbot : ∀ K : Ideal S, e K = ⊥ ↔ K = ⊥ := fun K => by
    rw [← e.map_bot]
    exact e.injective.eq_iff
  refine ⟨φ.symm.toEquiv.nontrivial, fun I J hI hJ hIJ => ?_⟩
  refine h (e I) (e J) (fun hc => hI ((hbot I).mp hc)) (fun hc => hJ ((hbot J).mp hc)) ?_
  rw [← map_inf, (hbot _).mpr hIJ]

/-- `P_105` ("uniform") is invariant under `ULift`. -/
theorem P_105.ulift_iff : RingPropertyULifts.{v, w} P_105 P_105 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P_105_transfer ULift.ringEquiv h, fun h => P_105_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
