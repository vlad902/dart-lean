module

public import Mathlib.LinearAlgebra.Matrix.Ideal
public import DartLean.Slop.Radicals.MatrixJacobson

public import DartLean.Slop.Rings.R_100110.KoetheLocal

import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

universe u v

namespace Koethe

/-! # Köthe's conjecture is false, and `MP_1`/`MP_2` fail for `P_22` and `P_49`

## What this file is

Köthe's conjecture is refuted, in Krempa's matrix form, by

> T. Adamczewski (packaging) / GPT-6 Astra (proof), *Köthe conjecture: disproof (Krempa's matrix
> form)*, <https://github.com/tadamcz/koethe>.

That proof module is **vendored and rechecked here**: `DartLean/Slop/Rings/R_100110/KoetheResolution.lean` is
its `Koethe/Resolutions/Koethe.lean` adapted from Lean v4.28.0 / Mathlib v4.28.0 to this
repository's toolchain (see that file's header for the licence and the list of adaptations).

## Why the witness needs nothing built around it

`MP_2 P_22` says: `J(R)` nil ⟹ `J(Mₙ R)` nil.  Since `J(Mₙ R) = Mₙ(J R)`
(`ring_jacobson_matrix`), a refutation needs the nil ring of Krempa's matrix form realized as the
Jacobson radical of a *unital* ring — and, for `P_49`, that ring must additionally be semipotent.
The classical `ℤ`-Dorroh hull `ℤ ⊕ N` realizes the radical but is **not** semipotent: its only
idempotents are `0` and `1` (if `e = (m,x)` then `m² = m`; `m = 0` forces `x` idempotent and nil,
`m = 1` forces `x = -x²` and `x` nil), so the left ideal `2R + N ⊄ J(R) = N` contains no nonzero
idempotent.  A hull over a *field* fixes this: `F·1 ⊕ N` is local with residue field `F`, hence
semipotent for free.

No such hull has to be constructed here, because the vendored R_100110.counterexample ring **already is
one**: it is `Unitization k A` for the nil non-unital `k`-algebra `A` of back-shift operators over
`k = AlgebraicClosure (ULift (ZMod 2))`, i.e. the field hull `k ⊕ A`, local with maximal ideal
`A`.  Its end-to-end statement `R_100110.counterexample` merely forgets this;
`DartLean/Slop/Rings/R_100110/KoetheLocal.lean` re-assembles the R_100110.counterexample once from the vendored internals
keeping the conjunct `∀ x : R, x ∈ I ∨ IsUnit x`, and everything below is a two-line consequence.

## What is proved from it

`exists_nilRadical_witness`: a ring `S` that is semipotent (`P_48`) and has nil Jacobson radical
(so it satisfies both `P_22` and `P_49`) while `J(M₂(S))` is not nil (so `M₂(S)` satisfies
neither).  `S` is the R_100110.counterexample ring itself; `J(S) = I` because `I` is a nil ideal, hence
inside the radical, while every element outside `I` is a unit.

Downstream: `not_MP_2_P_22`, `not_MP_1_P_22`, `not_MP_2_P_49`, `not_MP_1_P_49`.
-/

/-- Nilness of a set of ring elements, copied verbatim from `Challenge.lean` in the `koethe`
repository (itself copied from `FormalConjectures/Wikipedia/Koethe.lean`).  The vendored module
declares the same predicate as `Koethe.IsNil`; this copy keeps the statement of
`KotherConjecture.variants.general_matrix.disproof` below self-contained in this namespace. -/
def IsNil {R : Type*} [Ring R] {S : Type*} [SetLike S R] (I : S) : Prop :=
  ∀ i ∈ I, IsNilpotent i

/-- Nilpotency of a square matrix is invariant under reindexing. -/
private theorem isNilpotent_of_reindex {R : Type*} [Ring R] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    {W : Matrix m m R} (h : IsNilpotent (Matrix.reindex e e W)) : IsNilpotent W := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hpow : (Matrix.reindexRingEquiv R e) (W ^ k) = 0 := by
    rw [map_pow]
    simpa [Matrix.coe_reindexRingEquiv] using hk
  exact (Matrix.reindexRingEquiv R e).injective (hpow.trans (map_zero _).symm)

open scoped Classical in
/-- The compared declaration of the `koethe` repository (`Challenge.lean`), transcribed verbatim
and re-derived here from `R_100110.counterexample`: the Formal Conjectures statement
`Koethe.KotherConjecture.variants.general_matrix` is false.

The vendored module proves this itself, as `Koethe.KotherConjecture.variants.general_matrix.disproof`
(`DartLean/Slop/Rings/R_100110/KoetheResolution.lean`); this copy exists only to certify that
`R_100110.counterexample_local` above is at least as strong as the theorem the Palomar submission
compares.  Nothing else in `dart-lean` uses it. -/
theorem KotherConjecture.variants.general_matrix.disproof :
    ¬ (∀ {R : Type u} [Ring R] {I : TwoSidedIdeal R},
      IsNil I → ∀ (n : Type v) [Fintype n], IsNil (TwoSidedIdeal.matrix n I)) := by
  intro h
  obtain ⟨R, _, I, hI, W, hWmem, hWnil⟩ := R_100110.counterexample.{u}
  -- transport the `Fin 2`-indexed witness to the universe-`v` index type `ULift (Fin 2)`
  -- the `DecidableEq` instance must be the classical one used by the statement itself
  let _dec : DecidableEq (ULift.{v} (Fin 2)) := fun a b => Classical.propDecidable (a = b)
  let e : Fin 2 ≃ ULift.{v} (Fin 2) := Equiv.ulift.symm
  have hmem : Matrix.reindex e e W ∈ TwoSidedIdeal.matrix (ULift.{v} (Fin 2)) I := by
    intro i j
    simpa using hWmem (e.symm i) (e.symm j)
  obtain ⟨k, hk⟩ := h (I := I) hI (ULift.{v} (Fin 2)) _ hmem
  refine hWnil (isNilpotent_of_reindex e ⟨k, ?_⟩)
  exact hk

/-! ## From the R_100110.counterexample to the two DART cells -/

/-- **The witness that kills `MP_1`/`MP_2` for `P_22` and for `P_49`.**

A ring `S` which is semipotent and has nil Jacobson radical — so it satisfies `P_22` and `P_49` —
whose `2 × 2` matrix ring has non-nil Jacobson radical, so `M₂(S)` satisfies neither.

`S` is the R_100110.counterexample ring of `R_100110.counterexample_local`, local with maximal ideal the nil ideal
`I`: `I ⊆ J(S)` because `I` is nil, and every element outside `I` is a unit, so `J(S) = I` is nil
and every left ideal `L ⊄ J(S)` contains a unit, hence `1`.  The non-nilpotent matrix over `I`
produced there is a non-nilpotent element of `J(M₂ S) = M₂(J S)`. -/
theorem exists_nilRadical_witness :
    ∃ (S : Type u) (_ : Ring S),
      (∀ x ∈ Ring.jacobson S, IsNilpotent x) ∧
      (∀ L : Ideal S, ¬ L ≤ Ring.jacobson S → ∃ e ∈ L, IsIdempotentElem e ∧ e ≠ 0) ∧
      ¬ (∀ x ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) S), IsNilpotent x) := by
  classical
  obtain ⟨R, _, I, hI, hlocal, W, hWmem, hWnil⟩ := R_100110.counterexample_local.{u}
  -- `I ⊆ J(R)`: a nil ideal is contained in the Jacobson radical
  have hIJ : ∀ x ∈ I, x ∈ Ring.jacobson R := by
    intro x hx
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    exact fun z => (hI _ (I.mul_mem_left z x hx)).isUnit_one_add
  refine ⟨R, ‹Ring R›, ?_, ?_, ?_⟩
  · -- `J(R) = I`, hence nil
    intro y hy
    refine (hlocal y).elim (hI y) fun hyu => ?_
    -- a unit in the radical forces the zero ring
    obtain ⟨u, rfl⟩ := hyu
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hy
    have h0 : IsUnit (1 + (-(↑u⁻¹ : R)) * (u : R)) := hy _
    rw [neg_mul, Units.inv_mul, add_neg_cancel] at h0
    have := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp h0)
    exact ⟨1, Subsingleton.elim _ _⟩
  · -- semipotent: `R` is local, so a left ideal outside `J(R)` contains a unit, hence `1`
    intro L hL
    obtain ⟨y, hyL, hyJ⟩ : ∃ y ∈ L, y ∉ Ring.jacobson R := by
      by_contra hc
      push Not at hc
      exact hL hc
    obtain ⟨u, rfl⟩ := (hlocal y).resolve_left fun h => hyJ (hIJ _ h)
    have hone : (1 : R) ∈ L := by simpa using L.mul_mem_left (↑u⁻¹ : R) hyL
    refine ⟨1, hone, IsIdempotentElem.one, ?_⟩
    intro h1
    have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    exact hyJ (by rw [Subsingleton.elim (u : R) 0]; exact Submodule.zero_mem _)
  · -- `W ∈ M₂(I) ⊆ M₂(J R) = J(M₂ R)` is not nilpotent
    intro hnil
    refine hWnil (hnil W ?_)
    rw [ring_jacobson_matrix, Ideal.mem_matrix]
    exact fun i j => hIJ _ (hWmem i j)

end Koethe

end DartLean
