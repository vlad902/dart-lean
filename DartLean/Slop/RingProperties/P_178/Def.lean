module

public import DartLean.RingProperty
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace DartLean

/-- `PROP_000178`, "subdirectly irreducible": DART states it as "the intersection of
nonzero (two-sided) ideals is nonzero".

We formalize it as: there is a nonzero two-sided ideal contained in every nonzero
two-sided ideal (the *monolith*). This is the standard reformulation and is equivalent
to DART's literal phrasing: `⨅ {J : TwoSidedIdeal R // J ≠ ⊥} J ≠ ⊥` gives such a
minimum (the infimum itself is nonzero and below every nonzero ideal), and conversely
a nonzero `I` below every nonzero `J` is `≤` that infimum, so the infimum is nonzero.
Note the degenerate case `R = 0`: there the infimum over the empty family is `⊤ = ⊥`,
so DART's phrasing makes the zero ring *not* subdirectly irreducible, and our version
agrees (no `I ≠ ⊥` exists). Since two-sided ideals are closed under both left and right
multiplication, the notion is `op`-invariant, matching DART's `symmetric = true`. -/
@[dart_property]
def P_178 : SymmetricRingProperty where
  toPred R := ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ ∀ J : TwoSidedIdeal R, J ≠ ⊥ → I ≤ J
  well_defined {R S} _ _ φ h := by
    obtain ⟨I, hI, hmin⟩ := h
    have e := φ.mapTwoSidedIdeal
    refine ⟨e I, fun hc ↦ hI ?_, fun J hJ ↦ ?_⟩
    · rw [← e.symm_apply_apply I, hc, e.symm.map_bot]
    · have hJ' : e.symm J ≠ ⊥ := fun hc ↦ hJ (by rw [← e.apply_symm_apply J, hc, e.map_bot])
      have hle := e.monotone (hmin _ hJ')
      rwa [e.apply_symm_apply] at hle
  symmetric {R} _ h := by
    obtain ⟨I, hI, hmin⟩ := h
    have e := TwoSidedIdeal.opOrderIso (R := R)
    refine ⟨e I, fun hc ↦ hI ?_, fun J hJ ↦ ?_⟩
    · rw [← e.symm_apply_apply I, hc, e.symm.map_bot]
    · have hJ' : e.symm J ≠ ⊥ := fun hc ↦ hJ (by rw [← e.apply_symm_apply J, hc, e.map_bot])
      have hle := e.monotone (hmin _ hJ')
      rwa [e.apply_symm_apply] at hle

section

universe v w

/-- Heterogeneous transfer of `P_178`'s predicate (subdirectly irreducible) along a ring
isomorphism. -/
theorem P178.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∃ I : TwoSidedIdeal R, I ≠ ⊥ ∧ ∀ J : TwoSidedIdeal R, J ≠ ⊥ → I ≤ J) :
    ∃ I : TwoSidedIdeal S, I ≠ ⊥ ∧ ∀ J : TwoSidedIdeal S, J ≠ ⊥ → I ≤ J := by
  obtain ⟨I, hI, hmin⟩ := h
  have e := φ.mapTwoSidedIdeal
  refine ⟨e I, fun hc ↦ hI ?_, fun J hJ ↦ ?_⟩
  · rw [← e.symm_apply_apply I, hc, e.symm.map_bot]
  · have hJ' : e.symm J ≠ ⊥ := fun hc ↦ hJ (by rw [← e.apply_symm_apply J, hc, e.map_bot])
    have hle := e.monotone (hmin _ hJ')
    rwa [e.apply_symm_apply] at hle

/-- `P_178` is invariant under `ULift`. -/
theorem P_178.ulift_iff : RingPropertyULifts.{v, w} P_178 P_178 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P178.of_ringEquiv ULift.ringEquiv h, fun h => P178.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
