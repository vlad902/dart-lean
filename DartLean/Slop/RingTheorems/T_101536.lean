module

public import DartLean.Slop.CSContinuous.SemiregularCSQuotient
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

/-! # Semiregular left CS rings are clean

The Jacobson quotient of a semiregular left CS ring is von Neumann regular and again left CS
(`isCSRing_quotient_jacobson_of_isSemiregularRing`). A regular left CS ring is clean by
V. P. Camillo, D. Khurana, T. Y. Lam, W. K. Nicholson, Y. Zhou, *Continuous modules are clean*,
J. Algebra **304** (2006) 94–111, Theorem 3.7 at `M = _R R`
(`CleanContinuous.isClean_of_isVonNeumannRegular_of_isCSRing`). Cleanness lifts from `R ⧸ J(R)`
because idempotents lift there, as in the proof of that paper's Theorem 3.9. The paper does not
state this rule for semiregular CS rings.
-/

namespace DartLean

variable {R : Type*} [Ring R]

/-- A semiregular left CS ring is clean. -/
@[dart_ring_theorem]
theorem T_101536 : P_50 R ∧ P_110.left R → P_52 R := by
  rintro ⟨h50, hCS⟩
  have hsemi := isSemiregularRing_of_p50 h50
  have hlift : ∀ b : R ⧸ Ring.jacobson R, IsIdempotentElem b →
      ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson R) e = b := by
    intro b hb
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact liftRad_of_isSemiregularRing hsemi x hb
  exact p₅₂_iff_isClean.mpr (isClean_of_quotient_jacobson hlift
    (CleanContinuous.isClean_of_isVonNeumannRegular_of_isCSRing h50.2
      (isCSRing_quotient_jacobson_of_isSemiregularRing (isCSRing_of_P_110 hCS) hsemi)))

end DartLean
