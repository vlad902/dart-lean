module

public import DartLean.Slop.Framework.RingRelationMeta

/-!
# Relation-witnessed refutations of `MP_15` (Rule I)

`MP_15` ("passes to finitely generated commutative algebras") is stronger than `MP_12`
(polynomial rings) and `MP_4` (quotients) on commutative rings: `B[X]` and every surjective image
of `B` are finite-type `B`-algebras.  This file packages that as universe-polymorphic refuters
mirroring `PolynomialRingOf.not_MP_12` / `ImageOf.not_MP_4` (`DartLean/Slop/Framework/RingRelationMeta.lean`),
so every *commutative* DaRT relation witness for `¬MP_12` / `¬MP_4` also refutes `MP_15`.
-/

@[expose] public section

universe v w

namespace DartLean

open Polynomial

namespace PolynomialRingOf

/-- A commutative `A ≅ B[X]` refutes `MP_15`: `(ULift B)[X]` is a finite-type `ULift B`-algebra
isomorphic to `ULift A`. -/
theorem not_MP_15 {P : RingProperty.{max v w}} {A B : Type v} [CommRing A] [CommRing B]
    [Nontrivial B] (h : PolynomialRingOf A B) (hB : P.left (ULift.{w} B))
    (hA : ¬ P.left (ULift.{w} A)) : ¬ MP_15.{max v w} P := by
  intro hP
  obtain ⟨φ⟩ := h.ulift.{v, w}
  exact hA (P.well_defined φ.symm (hP (R := ULift.{w} B) (ULift.{w} B)[X] hB))

end PolynomialRingOf

namespace ImageOf

/-- A commutative nontrivial surjective image `A` of `B` refutes `MP_15`: `ULift A` is a
finite-type `ULift B`-algebra via the lifted surjection. -/
theorem not_MP_15 {P : RingProperty.{max v w}} {A B : Type v} [CommRing A] [CommRing B]
    [Nontrivial A] (h : ImageOf A B) (hB : P.left (ULift.{w} B))
    (hA : ¬ P.left (ULift.{w} A)) : ¬ MP_15.{max v w} P := by
  intro hP
  obtain ⟨f, hf⟩ := h.ulift.{v, w}
  let _ := f.toAlgebra
  have : Algebra.FiniteType (ULift.{w} B) (ULift.{w} A) :=
    (RingHom.FiniteType.of_surjective f hf)
  exact hA (hP (R := ULift.{w} B) (ULift.{w} A) hB)

end ImageOf

end DartLean
