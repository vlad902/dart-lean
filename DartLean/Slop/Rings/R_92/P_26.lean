module

public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_92.Def
public import Mathlib.RingTheory.KrullDimension.Zero

@[expose] public section

open MvPolynomial

namespace DartLean

/-- `R_91 = ℝ[x, y]/(x² + y² − 1)` is semiprimitive: it is a Jacobson ring (a finitely generated
`ℝ`-algebra) and a domain, so `J = nil = 0`. -/
theorem jacobson_quotient_I_91_eq_bot :
    Ring.jacobson (MvPolynomial (Fin 2) ℝ ⧸ I_91) = ⊥ := by
  have : IsDomain (MvPolynomial (Fin 2) ℝ ⧸ I_91) := isDomain_quotient_I_91
  rw [← Ideal.jacobson_bot]
  exact IsJacobsonRing.out' _ Ideal.isRadical_bot

/-- **`RING_000092` lifts idempotents modulo its Jacobson radical** (`PROP_000026`).
`R̂ ⧸ J(R̂) ≃+* R_91 ⧸ J(R_91)` (`AdicCompletionEngines.quotJacobsonEquiv`, from
`ker(R̂ ↠ R_91) ≤ J(R̂)`), and `J(R_91) = 0` (`jacobson_quotient_I_91_eq_bot`), so `R̂ ⧸ J(R̂)`
is a domain: its only idempotents are `0` and `1`, which lift. -/
@[dart_ring_property]
theorem P_26_R_92 : P_26 R_92 := by
  change ∀ e' : AdicCompletion I_91 (MvPolynomial (Fin 2) ℝ) ⧸
      Ring.jacobson (AdicCompletion I_91 (MvPolynomial (Fin 2) ℝ)), IsIdempotentElem e' →
    ∃ e, IsIdempotentElem e ∧ Ideal.Quotient.mk _ e = e'
  intro e' he'
  set ψ := AdicCompletionEngines.quotJacobsonEquiv I_91
  have : IsDomain (MvPolynomial (Fin 2) ℝ ⧸ I_91) := isDomain_quotient_I_91
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ψ e')
  have hai : IsIdempotentElem a := by
    have h1 := he'.map ψ
    rw [← ha, IsIdempotentElem, ← map_mul, Ideal.Quotient.eq, jacobson_quotient_I_91_eq_bot,
      Ideal.mem_bot, sub_eq_zero] at h1
    exact h1
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hai with h0 | h1
  · refine ⟨0, IsIdempotentElem.zero, ?_⟩
    apply ψ.injective
    rw [← ha, h0, map_zero, map_zero, map_zero]
  · refine ⟨1, IsIdempotentElem.one, ?_⟩
    apply ψ.injective
    rw [← ha, h1, map_one, map_one, map_one]

end DartLean
