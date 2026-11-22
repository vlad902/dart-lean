module

public import DartLean.Slop.Rings.R_100110.KoetheResolution

@[expose] public section

/-!
# The Köthe counterexample ring is local

`DartLean/Slop/Rings/R_100110/KoetheResolution.lean` is the vendored disproof of Köthe's conjecture in Krempa's
matrix form.  Its end-to-end statement `R_100110.counterexample` produces a ring `R`, a
nil two-sided ideal `I ⊆ R` and a non-nilpotent `W ∈ M₂(I)`, but forgets everything else about `R`
— in particular that `R` is `Unitization k A` for the nil non-unital `k`-algebra `A` of back-shift
operators, i.e. that it is the **field hull** `k ⊕ A` of a nil algebra.

That forgotten fact is exactly what the reduction to `PROP_000022` / `PROP_000049` needs.  A hull
over a field is *local* with maximal ideal `A`, which gives `J(R) = A` nil (`P_22`) and
semipotence for free (`P_49`); the `ℤ`-Dorroh hull would give the first but not the second, since
`ℤ ⊕ A` has no idempotents besides `0` and `1`.

So this file re-assembles the counterexample once, from the vendored internals, keeping the extra
conjunct

    ∀ x : R, x ∈ I ∨ IsUnit x

i.e. `R` is local with maximal ideal `I`.  `counterexample_local` below is the result; it is
`R_100110.counterexample` with that conjunct added, and its proof is the composition of
`exists_witness_of_nil_subalgebra` and `witness_from_nil_positive` inlined at the concrete shift
algebra, plus `isUnit_or_mem_augmentationIdeal`.  Nothing in the vendored file is modified.

This file is `dart-lean`'s own work, not part of the vendored proof.
-/

noncomputable section

namespace R_100110

universe u v

namespace ShiftWitness

/-- **The unitization of a nil non-unital subalgebra over a field is local**, with maximal ideal
the augmentation ideal: an element `x` with `x.fst ≠ 0` factors as
`inl x.fst * (1 + inr (x.fst⁻¹ • x.snd))`, a unit times `1 + nilpotent`. -/
theorem isUnit_or_mem_augmentationIdeal {k : Type u} [Field k] {B : Type v} [Ring B]
    [Nontrivial B] [Algebra k B] (A : NonUnitalSubalgebra k B) (hA : ∀ x ∈ A, IsNilpotent x)
    (x : Unitization k A) : x ∈ augmentationIdeal A ∨ IsUnit x := by
  by_cases hc : x.fst = 0
  · exact Or.inl ((mem_augmentationIdeal A x).mpr hc)
  refine Or.inr ?_
  have hnil : IsNilpotent (Unitization.inr (x.fst⁻¹ • x.snd) : Unitization k A) :=
    augmentationIdeal_nil A hA _ (by simp)
  have hunit : IsUnit (Unitization.inl x.fst : Unitization k A) := by
    simpa using (isUnit_iff_ne_zero.mpr hc).map (Unitization.inlRingHom k A)
  have hx : x = Unitization.inl x.fst * (1 + Unitization.inr (x.fst⁻¹ • x.snd)) := by
    rw [mul_add, mul_one, Unitization.inl_mul_inr, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Unitization.inl_fst_add_inr_snd_eq]
  rw [hx]
  exact hunit.mul hnil.isUnit_one_add

end ShiftWitness

section

variable {k : Type u} [Field k]

-- Keep the scalar module structure definitionally aligned with the algebra API, exactly as in the
-- corresponding sections of the vendored file.
local instance : Module k (ShiftWitness.End (RatFunc k)) := Algebra.toModule

open ShiftWitness

/-- **`R_100110.counterexample`, with the locality of the witness recorded.**

The counterexample ring is the unitization of the nil shift algebra over
`GroundField = AlgebraicClosure (ULift (ZMod 2))`, hence local with maximal ideal the nil
augmentation ideal `I`.  That is what makes it a witness for `PROP_000022` *and* `PROP_000049`;
see `DartLean/Slop/Rings/R_100110/Koethe.lean`. -/
theorem counterexample_local :
    ∃ (R : Type u) (_ : Ring R) (I : TwoSidedIdeal R),
      (∀ x ∈ I, IsNilpotent x) ∧ (∀ x : R, x ∈ I ∨ IsUnit x) ∧
        ∃ W : Matrix (Fin 2) (Fin 2) R,
          W ∈ TwoSidedIdeal.matrix (Fin 2) I ∧ ¬ IsNilpotent W := by
  obtain ⟨v, hv⟩ := exists_universalMortalSequence (GroundField.{u})
    (maskMortality (GroundField.{u}))
  have hA : ∀ x ∈ positiveAlgebra v, IsNilpotent x :=
    nil_of_all_pencils_nil (backShift (K := RatFunc (GroundField.{u})) v) (all_pencils_nil v hv)
  have hI := augmentationIdeal_nil (positiveAlgebra v) hA
  refine ⟨Unitization (GroundField.{u}) (positiveAlgebra v), inferInstance,
    augmentationIdeal (positiveAlgebra v), hI,
    isUnit_or_mem_augmentationIdeal (positiveAlgebra v) hA, ?_⟩
  let ψ : Unitization (GroundField.{u}) (positiveAlgebra v) →+* End (RatFunc (GroundField.{u})) :=
    (NonUnitalSubalgebra.unitization (positiveAlgebra v)).toRingHom
  let a' : Fin 3 → Unitization (GroundField.{u}) (positiveAlgebra v) := fun i =>
    Unitization.inr ⟨backShift (K := RatFunc (GroundField.{u})) v i,
      NonUnitalAlgebra.subset_adjoin _ (Set.mem_range_self i)⟩
  have hψ : ∀ i, ψ (a' i) = backShift (K := RatFunc (GroundField.{u})) v i := by
    intro i
    simp [ψ, a', NonUnitalSubalgebra.unitization_apply]
  refine nonnil_matrix_of_fixed_vector _ hI ψ a' (fun i => by simp [a'])
    (RatFunc.X : RatFunc (GroundField.{u})) RatFunc.X_ne_zero (eigenvector v)
    (eigenvector_ne_zero v) ?_
  simpa only [hψ] using combined_shift_eigenvector v hv.1

end

end R_100110
