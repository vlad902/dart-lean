module

public import DartLean.Slop.CSContinuous.QuasiContinuousPInfQuotient
public import DartLean.Slop.Regular.DirectlyInfiniteNotMax
public import DartLean.Slop.Socle.MarkovMaxPI

@[expose] public section

/-! # `T_102355` — Left quasi-continuous, right max ⟹ Dedekind finite

**Statement.** *"ring is quasi-continuous on the left AND ring is max ring on the right ===> ring
is Dedekind finite"*.

No published source is known; the proof is this project's own.

## Proof outline

Suppose `R` is left quasi-continuous and not Dedekind finite.

1. Let `E` be the injective hull of `R` as a left module and `A` the opposite of `End E` modulo the
   endomorphisms with essential kernel.  `A` is von Neumann regular and left CS, and every
   idempotent of `A` comes from an element of `R` (Mohamed–Müller, *Continuous and Discrete
   Modules*, Theorem 2.8).
2. `A` is not Dedekind finite, so it has a nonzero central corner `S` that is left self-injective
   and properly infinite.  Matrix units write every element of `S` in terms of idempotents of `S`,
   so `R → A → S` is surjective (`QCPInfQuotient.exists_pInf_quotient`).
3. If `R` is right max then so is its quotient `S`, and a regular, left self-injective, right max
   ring is Dedekind finite (`InjectiveNoMaximal.isDedekindFiniteMonoid_of_P_148_right`), a
   contradiction.
-/

namespace DartLean

universe u

/-- **T_102355**: a left quasi-continuous, right max ring is Dedekind finite. -/
@[dart_ring_theorem]
theorem T_102355 {R : Type u} [Ring R] : P_109.left R ∧ P_148.right R → P_41 R := by
  rintro ⟨h109, h148⟩
  by_contra hdf
  obtain ⟨S, _, f, hf, _, hreg, hinj, hpi⟩ := QCPInfQuotient.exists_pInf_quotient h109 hdf
  exact QCPInfQuotient.not_isDedekindFiniteMonoid_of_pInf_one hpi
    (InjectiveNoMaximal.isDedekindFiniteMonoid_of_P_148_right hreg hinj
      (MarkovMaxPI.P_148_right_of_surjective f hf h148))

/-- Right-handed mirror of `T_102355`: a right quasi-continuous, left max ring is Dedekind
finite. -/
theorem T_102355_right {R : Type u} [Ring R] : P_109.right R ∧ P_148.left R → P_41 R :=
  fun ⟨h109, h148⟩ => (SymmetricRingProperty.symmetric_iff R P_41).mpr
    (T_102355 (R := Rᵐᵒᵖ) ⟨h109, RingProperty.right_op_of_left R h148⟩)

end DartLean
