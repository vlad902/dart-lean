module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Idempotents

@[expose] public section

namespace DartLean

/-- DART's `PROP_000039`, "orthogonally finite": every family of orthogonal idempotents of `R`
is finite, i.e. `R` contains no infinite family of pairwise-orthogonal *nonzero* idempotents.

We state this with the index type fixed to `ℕ`: "there is no `ℕ`-indexed family of nonzero
orthogonal idempotents". That is equivalent to the literal reading over an arbitrary infinite
index type, because a family of nonzero orthogonal idempotents is automatically injective
(if `e i = e j` with `i ≠ j` then `0 = e i * e j = (e i) ^ 2 = e i`, contradicting `e i ≠ 0`),
so any infinite such family restricts along an injection `ℕ ↪ I` to a `ℕ`-indexed one.

The nonzero-ness clause is essential: without it the constant zero family is an infinite family
of orthogonal idempotents in *every* ring, and no ring would be orthogonally finite. DART's
"families of orthogonal idempotents" is the standard usage (Lam, *Lectures on Modules and
Rings*, §6C, "orthogonally finite"), where the idempotents are understood to be nonzero.

`OrthogonalIdempotents` is Mathlib's bundling (`Mathlib.RingTheory.Idempotents`): `idem`, plus
`ortho : Pairwise (e · * e · = 0)`. Note `Pairwise` quantifies over *all* ordered pairs `i ≠ j`,
so it already demands both `e i * e j = 0` and `e j * e i = 0` — the standard two-sided reading
of "orthogonal" (`ef = fe = 0`). That is exactly why the notion is left-right self-dual: passing
to `Rᵐᵒᵖ` just swaps the two conjuncts, matching DART's `symmetric = true`. -/
@[dart_property]
def P_39 : SymmetricRingProperty where
  toPred R := ¬ ∃ e : ℕ → R, OrthogonalIdempotents e ∧ ∀ n, e n ≠ 0
  well_defined {R S} _ _ φ h := by
    rintro ⟨e, he, hne⟩
    refine h ⟨fun n => φ.symm (e n), ⟨fun n => ?_, fun i j hij => ?_⟩, fun n hn => ?_⟩
    · exact (he.idem n).map (φ.symm : S →+* R)
    · simpa using congrArg (φ.symm : S →+* R) (he.ortho hij)
    · exact hne n (by simpa using congrArg (φ : R →+* S) hn)
  symmetric {R} _ h := by
    rintro ⟨e, he, hne⟩
    refine h ⟨fun n => (e n).unop, ⟨fun n => ?_, fun i j hij => ?_⟩, fun n hn => ?_⟩
    · simpa [IsIdempotentElem] using congrArg MulOpposite.unop (he.idem n)
    · simpa using congrArg MulOpposite.unop (he.ortho hij.symm)
    · exact hne n (MulOpposite.unop_injective hn)

section

universe v w

private theorem P_39.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ¬ ∃ e : ℕ → R, OrthogonalIdempotents e ∧ ∀ n, e n ≠ 0) :
    ¬ ∃ e : ℕ → S, OrthogonalIdempotents e ∧ ∀ n, e n ≠ 0 := by
  rintro ⟨e, he, hne⟩
  refine h ⟨fun n => φ.symm (e n), ⟨fun n => ?_, fun i j hij => ?_⟩, fun n hn => ?_⟩
  · exact (he.idem n).map (φ.symm : S →+* R)
  · simpa using congrArg (φ.symm : S →+* R) (he.ortho hij)
  · exact hne n (by simpa using congrArg (φ : R →+* S) hn)

/-- `P_39` is invariant under `ULift`. -/
theorem P_39.ulift_iff : RingPropertyULifts.{v, w} P_39 P_39 := fun {R : Type v} [Ring R] =>
  ⟨P_39.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_39.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
