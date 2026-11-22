module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_92.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-- The image of `f = x² + y² − 1` in `R_92` is nonzero: already at level `2` of the tower,
`f ∉ (f²)` since `f` is a nonzero nonunit of the domain `ℝ[x, y]`. -/
theorem of_f_91_ne_zero_p6 : AdicCompletion.of I_91 (MvPolynomial (Fin 2) ℝ) f_91 ≠ 0 := by
  intro h
  have h2 := congrArg (fun z : AdicCompletion I_91 (MvPolynomial (Fin 2) ℝ) => z.val 2) h
  simp only [AdicCompletion.of_apply, AdicCompletion.val_zero, Pi.zero_apply] at h2
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top,
    I_91, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  obtain ⟨g, hg⟩ := h2
  have h1 : f_91 * (1 - f_91 * g) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← sq, ← hg]; ring
  rcases mul_eq_zero.mp h1 with h0 | h0
  · exact f_91_ne_zero h0
  · exact f_91_prime.not_isUnit
      (IsUnit.of_mul_eq_one (b := g) (by rw [sub_eq_zero] at h0; exact h0.symm))

/-- **`RING_000092` is not semiprimitive** (`PROP_000006`): `f = x² + y² − 1` lies in the
kernel of `R̂ ↠ R ⧸ I = R_91`, which is inside `J(R̂)` (`AdicCompletionEngines.ker_le_jacobson`,
Atiyah–Macdonald 10.15), and `f ≠ 0` in `R̂` (`of_f_91_ne_zero_p6`). -/
@[dart_ring_property]
theorem not_P_6_R_92 : ¬ P_6 R_92 := by
  intro h
  change Ring.jacobson (AdicCompletion I_91 (MvPolynomial (Fin 2) ℝ)) = ⊥ at h
  have hmem : AdicCompletion.of I_91 (MvPolynomial (Fin 2) ℝ) f_91 ∈
      Ring.jacobson (AdicCompletion I_91 (MvPolynomial (Fin 2) ℝ)) := by
    refine AdicCompletionEngines.ker_le_jacobson I_91 ?_
    rw [RingHom.mem_ker]
    change π_91 f_91 = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [h] at hmem
  exact of_f_91_ne_zero_p6 hmem

end DartLean
