module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Surjections out of free algebras

Small helpers for DaRT ring relations of the form "`B` is a homomorphic image of a free algebra".
-/

@[expose] public section

namespace DartLean.RingRelations

open Function

/-- Renaming the generators of a free algebra along a surjection `g : Y → X` gives a surjection
`R⟨Y⟩ → R⟨X⟩` (split by renaming along a right inverse of `g`). -/
theorem freeAlgebra_lift_ι_comp_surjective {R X Y : Type*} [CommSemiring R] {g : Y → X}
    (hg : Surjective g) : Surjective (FreeAlgebra.lift R (FreeAlgebra.ι R ∘ g)) := by
  have h : (FreeAlgebra.lift R (FreeAlgebra.ι R ∘ g)).comp
      (FreeAlgebra.lift R (FreeAlgebra.ι R ∘ surjInv hg)) = AlgHom.id R _ := by
    ext x
    simp [surjInv_eq hg x]
  exact fun a => ⟨_, AlgHom.congr_fun h a⟩

/-- An algebra hom whose range contains a generating set is surjective. -/
theorem algHom_surjective_of_adjoin {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {s : Set B} (hs : Algebra.adjoin R s = ⊤)
    (h : s ⊆ Set.range f) : Surjective f := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← hs]
  exact Algebra.adjoin_le fun b hb => h hb

/-- The free algebra on `σ` surjects onto the polynomial ring in the variables `σ`,
`ι i ↦ X i` (abelianization). -/
theorem freeAlgebra_lift_X_surjective (R σ : Type*) [CommSemiring R] :
    Surjective (FreeAlgebra.lift R (MvPolynomial.X : σ → MvPolynomial σ R)) :=
  algHom_surjective_of_adjoin _ (MvPolynomial.adjoin_range_X) (by
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeAlgebra.ι R i, FreeAlgebra.lift_ι_apply _ _⟩)

end DartLean.RingRelations
