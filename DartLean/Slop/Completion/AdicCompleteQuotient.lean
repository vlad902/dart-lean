module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.CategoryTheory.Category.Init

@[expose] public section

/-! # Ideal-adic completeness of quotients and of completions

General facts about ideal-adic completeness of (non-local) commutative rings, used for Marot's
lifting theorem (`DartLean/Slop/Completion/MarotLifting.lean`):

* `isAdicComplete_quotient_of_isAdicComplete`: a quotient `A ⧸ J` of an `𝔞`-adically complete
  Noetherian ring is `𝔞 (A ⧸ J)`-adically complete (Stacks
  [0325](https://stacks.math.columbia.edu/tag/0325) without the local hypothesis);
* `AdicCompletion.quotientMapEquiv`: `Â ⧸ I Â ≃+* R ⧸ I` for `I` finitely generated.

`AdicCompletion.isAdicComplete_self` (Mathlib) already says that `Â` is `I Â`-adically complete.
-/

namespace DartLean

universe u

/-- **A quotient of an `𝔞`-adically complete Noetherian ring is `𝔞`-adically complete**, as a ring
with the image ideal.  The completion map of `A ⧸ J` is surjective because it factors the
surjection `A^∧ ↠ (A ⧸ J)^∧` (`AdicCompletion.map_surjective_of_mkQ_comp_surjective`), and
Hausdorffness holds for every finite module over a Noetherian ring once `𝔞 ≤ Jac(A)`
(`IsHausdorff.of_le_jacobson`, `IsAdicComplete.le_jacobson`). -/
@[stacks 0325 "non-local version"]
theorem isAdicComplete_quotient_of_isAdicComplete {A : Type u} [CommRing A] [IsNoetherianRing A]
    (𝔞 : Ideal A) [IsAdicComplete 𝔞 A] (J : Ideal A) :
    IsAdicComplete (𝔞.map (algebraMap A (A ⧸ J))) (A ⧸ J) := by
  have hprec : IsPrecomplete 𝔞 (A ⧸ J) := by
    rw [← AdicCompletion.of_surjective_iff]
    have hh : Function.Surjective
        ((Submodule.mkQ (𝔞 • (⊤ : Submodule A (A ⧸ J)))).comp (J.mkQ : A →ₗ[A] A ⧸ J)) :=
      Submodule.mkQ_surjective _ |>.comp (Submodule.mkQ_surjective _)
    intro y
    obtain ⟨x, hx⟩ := AdicCompletion.map_surjective_of_mkQ_comp_surjective (I := 𝔞) hh y
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective 𝔞 A x
    exact ⟨J.mkQ a, by rw [← AdicCompletion.map_of]; exact hx⟩
  have hhaus : IsHausdorff 𝔞 (A ⧸ J) :=
    IsHausdorff.of_le_jacobson 𝔞 (A ⧸ J) 
      (Ideal.jacobson_bot (R := A) ▸ IsAdicComplete.le_jacobson 𝔞)
  have : IsAdicComplete 𝔞 (A ⧸ J) := ⟨⟩
  exact (IsAdicComplete.map_algebraMap_iff 𝔞 (A ⧸ J)).mpr this

/-- The same, stated with `Ideal.Quotient.mk`. -/
theorem isAdicComplete_quotient_mk_of_isAdicComplete {A : Type u} [CommRing A]
    [IsNoetherianRing A] (𝔞 : Ideal A) [IsAdicComplete 𝔞 A] (J : Ideal A) :
    IsAdicComplete (𝔞.map (Ideal.Quotient.mk J)) (A ⧸ J) :=
  isAdicComplete_quotient_of_isAdicComplete 𝔞 J

namespace AdicCompletion

open _root_.AdicCompletion

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- **`Â ⧸ I Â ≃+* R ⧸ I`** for a finitely generated ideal `I`: `evalOneₐ` is surjective with
kernel `I Â` (`AdicCompletion.ker_evalOneₐ_eq_map`). -/
noncomputable def quotientMapEquiv (fg : I.FG) :
    AdicCompletion I R ⧸ I.map (algebraMap R (AdicCompletion I R)) ≃+* R ⧸ I :=
  (Ideal.quotEquivOfEq (ker_evalOneₐ_eq_map I fg).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := (evalOneₐ I).toRingHom) (evalOneₐ_surjective I))

theorem quotientMapEquiv_mk (fg : I.FG) (x : AdicCompletion I R) :
    quotientMapEquiv I fg (Ideal.Quotient.mk _ x) = evalOneₐ I x :=
  rfl

theorem quotientMapEquiv_algebraMap (fg : I.FG) (r : R) :
    quotientMapEquiv I fg (Ideal.Quotient.mk _ (algebraMap R (AdicCompletion I R) r)) =
      Ideal.Quotient.mk I r := by
  rw [quotientMapEquiv_mk]
  exact (evalOneₐ I).commutes r

end AdicCompletion

end DartLean
