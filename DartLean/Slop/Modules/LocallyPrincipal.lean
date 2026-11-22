module

public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# Locally principal ideals

Two small facts used in the proof of the Auslander–Buchsbaum theorem:

* `DartLean.free_of_isPrincipal` — a principal ideal of a domain is free as a module;
* `DartLean.projective_of_free_localized` — an ideal of a Noetherian ring whose extension to every
  localization at a maximal ideal is free is projective.
-/

universe u

namespace DartLean

open Submodule

variable {S : Type u} [CommRing S]

/-- A principal ideal of a domain is free. -/
theorem free_of_isPrincipal [IsDomain S] (I : Ideal S) [hI : I.IsPrincipal] :
    Module.Free S I := by
  obtain ⟨g, hg⟩ := hI
  rcases eq_or_ne g 0 with rfl | hg0
  · have : Subsingleton I := by
      rw [show I = ⊥ by simpa using hg]
      infer_instance
    exact Module.Free.of_subsingleton S I
  · refine Module.Free.of_equiv (LinearEquiv.ofBijective
      (LinearMap.codRestrict (I.restrictScalars S) (LinearMap.toSpanSingleton S S g) ?_) ⟨?_, ?_⟩)
    · intro c
      simp only [LinearMap.toSpanSingleton_apply, restrictScalars_mem, hg]
      exact Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩
    · intro a b hab
      have : a * g = b * g := congrArg Subtype.val hab
      exact mul_right_cancel₀ hg0 this
    · rintro ⟨y, hy⟩
      rw [hg] at hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      exact ⟨c, by ext; simp⟩

/-- An ideal of a Noetherian ring whose extension to each localization at a maximal ideal is
free is projective. -/
theorem projective_of_free_localized [IsNoetherianRing S] (P : Ideal S)
    (H : ∀ (I : Ideal S) (_ : I.IsMaximal),
      Module.Free (Localization.AtPrime I) (P.map (algebraMap S (Localization.AtPrime I)))) :
    Module.Projective S P := by
  have : Module.FinitePresentation S P := Module.finitePresentation_of_finite _ _
  have inst : ∀ (I : Ideal S) (_ : I.IsMaximal),
      IsLocalizedModule I.primeCompl (Algebra.linearMap S (Localization.AtPrime I)) :=
    fun I _ ↦ isLocalizedModule_iff_isLocalization.mpr inferInstance
  refine Module.projective_of_localization_maximal'
    (Rₚ := fun I _ ↦ Localization.AtPrime I)
    (Mₚ := fun I hI ↦ ↥(P.localized' (Localization.AtPrime I) I.primeCompl
      (Algebra.linearMap S (Localization.AtPrime I))))
    (f := fun I hI ↦ P.toLocalized' (Localization.AtPrime I) I.primeCompl
      (Algebra.linearMap S (Localization.AtPrime I))) ?_
  intro I hI
  have hfree := H I hI
  have heq : P.localized' (Localization.AtPrime I) I.primeCompl
      (Algebra.linearMap S (Localization.AtPrime I)) =
      P.map (algebraMap S (Localization.AtPrime I)) := by
    rw [Submodule.localized'_eq_span]
    rfl
  rw [heq]
  infer_instance

end DartLean
