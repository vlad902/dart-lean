module

public import DartLean.Slop.Matrix.MatrixHereditary
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

universe u v

open CategoryTheory

namespace DartLean

/-! # `Mₙ(R)` is coherent when `R` is

The coherent analogue of `DartLean/Slop/Matrix/MatrixHereditary.lean`.  Two independent ingredients:

* `fgFinitePresented_pi` — over a **left coherent** ring (every f.g. left ideal is finitely
  presented, i.e. `P_87.left`) every f.g. submodule of `Rⁿ` is finitely presented, since `Rⁿ` is a
  coherent module (`Module.IsCoherent.pi`);
* `Corner.finitePresentation_of_sub_finitePresentation` (`DartLean/Slop/Matrix/CornerMorita.lean`) —
  the corner equivalence `M ↦ e • M` **reflects** finite presentation.

Putting them together at the full idempotent `E_{i₀i₀}` of `A = Mₙ(R)`, whose corner is `R`
(`Corner.matrixCornerEquiv`), gives `Corner.finitePresentation_matrix_ideal`: a f.g. left ideal
`I` of `A` has `e • I` a f.g. submodule of `e • A ≅ Rⁿ` (`Corner.matrixSubEquiv`), hence finitely
presented over the corner, hence `I` itself is finitely presented over `A`.  That is `MP_2` for
DART's `P_87`, which unlocks `MP_1` for it through `MP_1_of_MP_2_and_MP_8`.
-/

section Pi

variable {R : Type u} [Ring R]

/-- **Over a left coherent ring every f.g. submodule of `Rⁿ` is finitely presented.**

Coherence of `R` makes `Rⁿ` a coherent module (`Module.IsCoherent.pi`). -/
theorem fgFinitePresented_pi (hR : ∀ I : Ideal R, I.FG → Module.FinitePresentation R ↥I) (n : ℕ) :
    ∀ N : Submodule R (Fin n → R), N.FG → Module.FinitePresentation R N := by
  have : TauCeti.IsCoherentRing R := (P_87_iff R).mpr hR
  intro N hN
  exact Module.IsCoherent.finitePresentation_of_fg hN

end Pi

namespace Corner

section MatrixPayoff

open Matrix

variable {R : Type u} [Ring R] {n : ℕ}

/-- **`MP_2` for coherence (`P_87`)**: `Mₙ(R)` is left coherent whenever `R` is.

`E_{i₀i₀}` is a full idempotent of `A = Mₙ(R)` with corner `R`, so `M ↦ E_{i₀i₀} • M` is an
equivalence `ModuleCat A ≌ ModuleCat R` which *reflects* finite presentation
(`Corner.finitePresentation_of_sub_finitePresentation`).  For a f.g. left ideal `I` of `A`, the
`e`-part `E_{i₀i₀} • I` is finitely generated over the corner (`Corner.sub_finite_of_finite`) and
is (a copy of) a submodule of `E_{i₀i₀} • A`, which is free of rank `n` over the corner
(`Corner.matrixSubEquiv`); over the coherent corner a f.g. submodule of a free module of rank `n`
is finitely presented (`Module.IsCoherent`), so `E_{i₀i₀} • I` is finitely presented and hence
so is `I`. -/
theorem finitePresentation_matrix_ideal (i₀ : Fin n)
    (h : ∀ I : Ideal R, I.FG → Module.FinitePresentation R ↥I)
    (I : Ideal (Matrix (Fin n) (Fin n) R)) (hI : I.FG) :
    Module.FinitePresentation (Matrix (Fin n) (Fin n) R) ↥I := by
  classical
  have hS : ∀ J : Ideal (matrixUnit_idem (R := R) i₀).Corner, J.FG →
      Module.FinitePresentation (matrixUnit_idem (R := R) i₀).Corner ↥J :=
    P_87.well_defined (matrixCornerEquiv i₀).symm h
  have hSc : TauCeti.IsCoherentRing (matrixUnit_idem (R := R) i₀).Corner :=
    (P_87_iff _).mpr hS
  have hA : Module.IsCoherent (matrixUnit_idem (R := R) i₀).Corner
      ↥(sub (matrixUnit_idem (R := R) i₀) (Matrix (Fin n) (Fin n) R)) :=
    Module.IsCoherent.of_equiv (matrixSubEquiv i₀).symm
  have hIfin : Module.Finite (Matrix (Fin n) (Fin n) R) ↥I := Module.Finite.iff_fg.2 hI
  have hfin : Module.Finite (matrixUnit_idem (R := R) i₀).Corner
      ↥(sub (matrixUnit_idem (R := R) i₀) ↥I) :=
    sub_finite_of_finite (matrixUnit_idem (R := R) i₀) (matrixUnit_full i₀)
  have hinj := subMap_injective (matrixUnit_idem (R := R) i₀) I.subtype I.injective_subtype
  have hrange : (LinearMap.range (subMap (matrixUnit_idem (R := R) i₀) I.subtype)).FG :=
    Module.Finite.iff_fg.1 (Module.Finite.range _)
  have hr : Module.FinitePresentation (matrixUnit_idem (R := R) i₀).Corner
      ↥(LinearMap.range (subMap (matrixUnit_idem (R := R) i₀) I.subtype)) :=
    hA.finitePresentation_of_fg hrange
  have hfp : Module.FinitePresentation (matrixUnit_idem (R := R) i₀).Corner
      ↥(sub (matrixUnit_idem (R := R) i₀) ↥I) :=
    Module.FinitePresentation.of_equiv (R := (matrixUnit_idem (R := R) i₀).Corner)
      (M := ↥(LinearMap.range (subMap (matrixUnit_idem (R := R) i₀) I.subtype)))
      (N := ↥(sub (matrixUnit_idem (R := R) i₀) ↥I))
      (LinearEquiv.ofInjective _ hinj).symm
  exact finitePresentation_of_sub_finitePresentation (matrixUnit_idem (R := R) i₀)
    (matrixUnit_full i₀) hfp

end MatrixPayoff

end Corner

end DartLean
