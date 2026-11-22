module

public import DartLean.Slop.CommutativeAlgebra.JacobianRegularity

@[expose] public section

namespace DartLean

open IsLocalRing

universe u

/-! # A local form of the Jacobian criterion for a hypersurface

`DartLean/Slop/CommutativeAlgebra/RegularityDerivations.lean` has the criterion for `R ⧸ (f)` to be regular *everywhere*
(`isRegularRing_quotient_span_singleton_of_derivation`).  For a hypersurface that is singular
somewhere — for instance an affine modification `R[G/Q]` — what one needs instead is the
criterion at a single prime: if some derivation `D` of the ambient regular ring sends `f`
outside the prime, the localization there is regular.  This is Stacks
[07PF](https://stacks.math.columbia.edu/tag/07PF) combined with the localization step
`isRegularLocalRing_localization_of_quotient`. -/

/-- **Jacobian criterion at one prime.**  `P` regular, `f ∈ P`, and `Q` a prime of `P ⧸ (f)`
whose contraction avoids `D f`: then `(P ⧸ (f))_Q` is a regular local ring. -/
theorem isRegularLocalRing_localization_of_derivation {P : Type u} [CommRing P] [IsRegularRing P]
    (D : Derivation ℤ P P) {f : P} (Q : Ideal (P ⧸ Ideal.span ({f} : Set P))) [Q.IsPrime]
    (hDf : D f ∉ Q.comap (Ideal.Quotient.mk (Ideal.span ({f} : Set P)))) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  set p : Ideal P := Q.comap (Ideal.Quotient.mk (Ideal.span ({f} : Set P))) with hp
  have hpp : p.IsPrime := Ideal.comap_isPrime _ _
  have hfp : f ∈ p := by
    have hz : (Ideal.Quotient.mk (Ideal.span ({f} : Set P))) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    change (Ideal.Quotient.mk (Ideal.span ({f} : Set P))) f ∈ Q
    rw [hz]
    exact Q.zero_mem
  refine isRegularLocalRing_localization_of_quotient (Ideal.span ({f} : Set P)) Q ?_
  have hmap : (Ideal.span ({f} : Set P)).map (algebraMap P (Localization.AtPrime p))
      = Ideal.span (Set.range (fun _ : Fin 1 => algebraMap P (Localization.AtPrime p) f)) := by
    rw [Ideal.map_span]
    congr 1
    simp [Set.range_const]
  rw [hmap]
  refine isRegularLocalRing_quotient_of_derivations
    (fun _ : Fin 1 => algebraMap P (Localization.AtPrime p) f)
    (fun _ => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p f).2 hfp)
    (fun _ : Fin 1 => derivLocalization D p.primeCompl (Localization.AtPrime p)) ?_
  rw [Matrix.det_fin_one]
  simp only [Matrix.of_apply, derivLocalization_algebraMap]
  refine isUnit_iff_ne_zero.2 fun hcon => hDf ?_
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p (D f)).1
    ((IsLocalRing.residue_eq_zero_iff _).1 hcon)

end DartLean
