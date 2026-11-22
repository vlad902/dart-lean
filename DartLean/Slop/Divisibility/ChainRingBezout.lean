module

public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.RingProperties.P_87.Def
public import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public section

universe u

namespace DartLean

/-! # Chain rings are Bézout, and the converse test for `PROP_000087`

Two small pieces that the `PROP_000087` ("coherent") cells of the commutative chain rings need.

* `isBezout_of_preValuationRing` — Mathlib derives `IsBezout` from `ValuationRing`, which carries
  an `IsDomain` hypothesis; but the *only* input is `PreValuationRing` (`∀ a b, ∃ c, a * c = b ∨
  b * c = a`), which is DART's `PROP_000076` and holds for the nil chain rings
  `RING_000047`/`RING_000051` that are very far from domains.  With it,
  `BezoutCoherent.coherent_of_isBezout_of_fg_annihilator` becomes exactly DART's recurring reason
  *"the f.g. ideals are principal, and `ann(g)` is also principal"*.

* `not_P_87_of_not_fg_leftAnnihilator` — the **refutation** side of the same reason: a principal
  ideal `(g)` is finitely generated, and if it were finitely *presented* then
  `Module.FinitePresentation.fg_ker` applied to `r ↦ r · g` would make `ann(g)` finitely
  generated.  So a single element with a non-f.g. annihilator kills coherence. -/

section

variable {R : Type u} [CommRing R]

/-- **A commutative chain ring is Bézout.**  Deliberately *not* a global instance: it is enabled
locally (`haveI := isBezout_of_preValuationRing`) at the few places that need it. -/
theorem isBezout_of_preValuationRing [PreValuationRing R] : IsBezout R := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a b
  · refine ⟨⟨a, ?_⟩⟩
    rw [Ideal.submodule_span_eq, ← hc]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro x (rfl | rfl)
      · exact Ideal.subset_span rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rintro x rfl
      exact Ideal.subset_span (Set.mem_insert _ _)
  · refine ⟨⟨b, ?_⟩⟩
    rw [Ideal.submodule_span_eq, ← hc]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro x (rfl | rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.subset_span rfl
    · rintro x rfl
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- If a principal ideal `(g)` is finitely presented then `ann(g)` is finitely generated: it is
the kernel of the surjection `R → (g)`, `r ↦ r · g`. -/
theorem fg_leftAnnihilator_of_finitePresentation {g : R}
    (h : Module.FinitePresentation R (Ideal.span ({g} : Set R))) :
    (leftAnnihilator ({g} : Set R)).FG := by
  set f : R →ₗ[R] (Ideal.span ({g} : Set R)) :=
    (LinearMap.toSpanSingleton R R g).codRestrict _
      (fun r ↦ Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩) with hf
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨r, by ext; simp [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul]⟩
  have hker : LinearMap.ker f = leftAnnihilator ({g} : Set R) := by
    ext r
    simp [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [← hker]
  exact Module.FinitePresentation.fg_ker f hsurj

/-- **An element with a non-finitely-generated annihilator refutes coherence** (`PROP_000087`). -/
theorem not_P_87_of_not_fg_leftAnnihilator {g : R}
    (h : ¬ (leftAnnihilator ({g} : Set R)).FG) : ¬ P_87.left R := fun hcoh ↦
  h (fg_leftAnnihilator_of_finitePresentation
    (hcoh (Ideal.span ({g} : Set R)) (Submodule.fg_span_singleton g)))

end

section

/-! ## A ring with a principal left ideal that has non-finitely-generated annihilator is not left coherent -/

/-- `not_P_87_of_not_fg_leftAnnihilator` (above, stated for commutative rings) for an arbitrary
ring: if `ann_l(g)` is not finitely generated, the f.g. left ideal `Rg` is
not finitely presented, being `R ⧸ ann_l(g)`. -/
theorem not_P_87_left_of_not_fg_leftAnnihilator' {R : Type u} [Ring R] {g : R}
    (h : ¬ (leftAnnihilator ({g} : Set R)).FG) : ¬ P_87.left R := by
  intro hcoh
  have hfp := hcoh (Ideal.span ({g} : Set R)) (Submodule.fg_span_singleton g)
  set f : R →ₗ[R] (Ideal.span ({g} : Set R)) :=
    (LinearMap.toSpanSingleton R R g).codRestrict _
      (fun r ↦ Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩) with hf
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨r, by ext; simp [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul]⟩
  have hker : LinearMap.ker f = leftAnnihilator ({g} : Set R) := by
    ext r
    simp [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact h (hker ▸ Module.FinitePresentation.fg_ker f hsurj)

end

end DartLean
