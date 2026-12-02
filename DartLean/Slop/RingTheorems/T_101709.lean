module

public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingTheorems.T_214
public import DartLean.Slop.RingTheorems.T_101708

@[expose] public section

/-! # Self-injectivity for quasi-continuous rings with simple top and a nontrivial idempotent

A simple Jacobson quotient is prime, so the orthogonal-summand criterion for a prime top
applies. The resulting rule weakens continuity to quasi-continuity and replaces nonlocality
with the existence of a nontrivial idempotent. Continuity implies both quasi-continuity and
semipotence, and a nonlocal semipotent ring has a nontrivial idempotent.

Utumi, *On Continuous Rings and Self Injective Rings* (1965), Theorem 7.6, covers the
continuous case. The quasi-continuous case uses the orthogonal-summand decomposition from
Mohamed–Müller, *Continuous and Discrete Modules* (1990), Theorem 2.37. No published statement of
the strengthened implication was found.
-/

universe u

namespace DartLean

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101709 : P_29 R ∧ P_109.left R ∧ ¬ P_37 R → P_80.left R := by
  rintro ⟨hs, hqc, hidem⟩
  let _ : IsSimpleRing (R ⧸ Ring.jacobson R) := hs
  exact P_80_left_of_prime_top_of_quasiContinuous hqc T_214Aux.prime_of_isSimpleRing hidem

/-- Right-handed form of the self-injectivity criterion. -/
theorem T_101709_right : P_29 R ∧ P_109.right R ∧ ¬ P_37 R → P_80.right R := by
  rintro ⟨hs, hqc, hidem⟩
  exact T_101709 (R := Rᵐᵒᵖ) ⟨P_29.symmetric hs, hqc, fun h => hidem
    ((SymmetricRingProperty.symmetric_iff R P_37).mpr h)⟩

/-- A nonlocal left continuous ring with simple top is left self-injective. -/
theorem T_101709_of_continuous :
    P_29 R ∧ P_92.left R ∧ ¬ P_23 R → P_80.left R := by
  rintro ⟨hs, hcont, hnl⟩
  let _ : IsSimpleRing (R ⧸ Ring.jacobson R) := hs
  have : Nontrivial R := (Ideal.Quotient.mk_surjective (I := Ring.jacobson R)).nontrivial
  refine T_101709 ⟨hs, T_138 hcont, fun h37 => hnl (T_239 ⟨?_, h37⟩)⟩
  intro I hI
  obtain ⟨x, hxI, hxJ⟩ := IsConcreteLE.not_le_iff_exists.mp hI
  obtain ⟨e, he, heI, hsmall⟩ := isSemiregularRing_of_isCSRing_of_isC2 hcont.1 hcont.2 x
  refine ⟨e, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxI) heI, he, fun h0 => hxJ ?_⟩
  simpa [h0] using hsmall

end DartLean
