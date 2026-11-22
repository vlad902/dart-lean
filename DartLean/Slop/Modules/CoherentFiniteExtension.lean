module

public import DartLean.Slop.Matrix.MatrixCoherent
public import DartLean.Slop.FreeAlgebra.FreeAlgebraFir
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

/-! # Coherence descends along finite free ring extensions

If a ring `R` is a free *left* module with a finite basis over a left coherent ring `S`, compatibly
with multiplication (`IsScalarTower S R R`, i.e. `(s • r) * r' = s • (r * r')`), then `R` is left
coherent.  A finitely generated left ideal `I` of `R` is a finitely generated `S`-submodule of
`R ≅ Sᵐ`, hence finitely presented over `S`; the kernel of a surjection `Rⁿ ↠ I` is then a
finitely generated `S`-module (`Module.FinitePresentation.fg_ker`, `Rⁿ` being finite over `S`),
and its `S`-generators generate it over `R`.

The second result is that a free algebra over a field is left coherent: it is a fir
(`FA.free_of_ideal`), so a finitely generated left ideal is free of finite rank.
-/

namespace DartLean

namespace CoherentFiniteExtension

universe u v

/-- **Coherence descends along finite free extensions.**  If `R` has a finite basis as a left
`S`-module (with `IsScalarTower S R R`) and `S` is left coherent, then `R` is left coherent. -/
theorem P_87_left_of_basis {S : Type v} {R : Type u} [Ring S] [Ring R] [Module S R]
    [IsScalarTower S R R] {m : ℕ} (bR : Module.Basis (Fin m) S R) (hS : P_87.left S) :
    P_87.left R := by
  intro I hI
  have : Module.Finite S R := Module.Finite.of_basis bR
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  obtain ⟨n, l, hl⟩ := Module.Finite.exists_fin' R I
  -- `I` is finite over `S`
  have : Module.Finite S I := Module.Finite.of_surjective (l.restrictScalars S) hl
  -- `I` is finitely presented over `S`: an f.g. `S`-submodule of `R ≅ Sᵐ`
  have hIS : Module.FinitePresentation S I := by
    let j : I →ₗ[S] (Fin m → S) := bR.equivFun.toLinearMap.comp ((I.restrictScalars S).subtype)
    have hj : Function.Injective j := by
      intro x y h
      exact Subtype.ext (bR.equivFun.injective h)
    have hrange : (LinearMap.range j).FG := Module.Finite.iff_fg.mp (Module.Finite.range j)
    have : Module.FinitePresentation S ↥(LinearMap.range j) :=
      fgFinitePresented_pi hS m _ hrange
    exact Module.FinitePresentation.of_equiv (LinearEquiv.ofInjective j hj).symm
  -- the kernel is f.g. over `S`, hence over `R`
  have hker : (LinearMap.ker (l.restrictScalars S)).FG :=
    Module.FinitePresentation.fg_ker (l.restrictScalars S) hl
  obtain ⟨s, hs⟩ := hker
  refine Module.finitePresentation_of_free_of_surjective l hl ⟨s, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    have : x ∈ LinearMap.ker (l.restrictScalars S) := hs ▸ Submodule.subset_span hx
    simpa using this
  · intro x hx
    have hx' : x ∈ LinearMap.ker (l.restrictScalars S) := by simpa using hx
    rw [← hs] at hx'
    exact Submodule.span_le_restrictScalars S R (s : Set (Fin n → R)) hx'

end CoherentFiniteExtension

namespace FA

variable {K : Type*} [Field K] {σ : Type*}

/-- **A free algebra over a field is left coherent**: it is a fir (`FA.free_of_ideal`), so a
finitely generated left ideal is free and finitely generated, hence finitely presented. -/
theorem P_87_left : P_87.left (FA K σ) := by
  intro I hI
  have : Module.Free (FA K σ) I := free_of_ideal I
  have : Module.Finite (FA K σ) I := Module.Finite.iff_fg.mpr hI
  exact Module.finitePresentation_of_projective _ _

end FA

end DartLean
