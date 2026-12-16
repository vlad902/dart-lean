module

public import DartLean.Slop.Modules.SerreSplitting
public import DartLean.Slop.Rings.R_125.KrullDeviation
public import DartLean.Slop.Rings.R_224.Properties
public import Mathlib.RingTheory.SimpleRing.Congr
public import DartLean.Slop.Rings.R_224.Trace

@[expose] public section

/-! # The right FPF property of the Herbera–Menal restricted product -/

namespace DartLean

namespace R_224

/-- Six trace terms suffice for every nonzero left ideal of the coefficient Weyl algebra.
This uses a Gabriel–Rentschler Krull dimension upper bound of four. -/
theorem uniform_ideal_trace (m : ℕ) :
    ∃ n : ℕ, ∀ I : Ideal coefficientRing, I ≠ ⊥ →
      (∃ gen : Fin m → coefficientRing, Ideal.span (Set.range gen) = I) →
      ∃ (f : Fin n → I →ₗ[coefficientRing] coefficientRing) (y : Fin n → I),
        ∑ k, f k (y k) = 1 := by
  let : IsSimpleRing R_125 := P_3_R_125
  let : IsNoetherianRing R_125 := R_125.leftNoetherian
  let : IsSimpleRing coefficientRing := IsSimpleRing.of_ringEquiv coefficientEquiv inferInstance
  let : IsNoetherianRing coefficientRing := isNoetherianRing_of_ringEquiv R_125 coefficientEquiv
  obtain ⟨star⟩ := P_163_R_125
  let := star
  let e := (starRingEquiv (R := R_125)).trans coefficientEquiv.op
  let : IsNoetherianRing coefficientRingᵐᵒᵖ := isNoetherianRing_of_ringEquiv R_125 e
  have h : KrullDev.KLE (4 : Ordinal) (⊥ : Ideal coefficientRingᵐᵒᵖ) ⊤ :=
    R_125.leftKrullDev_le_four.of_surjective_ringHom e.toRingHom e.surjective
  exact ⟨6, fun I hI _ => exists_uniform_ideal_trace (n := 4) h I hI⟩

/-- Herbera–Menal, Example 1.6. The right-handed conclusion follows from the
left-handed trace calculation by the involution. -/
theorem right_fpf : P_79.right R_224 :=
  P_79.well_defined opEquiv (left_fpf_of_uniform_trace uniform_ideal_trace)

end R_224

@[dart_ring_property]
theorem P_79_right_R_224 : P_79.right R_224 := R_224.right_fpf

end DartLean
