module

public import DartLean.Slop.FPF.CentralNormFPF
public import DartLean.Slop.Rings.R_198.Properties
public import Mathlib.RingTheory.Polynomial.Opposites

@[expose] public section

open Polynomial MulOpposite

namespace DartLean

namespace R_198

/-- Coefficientwise quaternion conjugation, an anti-automorphism of `ℍ[X]` (`X` is central). -/
noncomputable def σ : (Quaternion ℝ)[X] →+* (Quaternion ℝ)[X]ᵐᵒᵖ :=
  (opRingEquiv (Quaternion ℝ)).symm.toRingHom.comp
    (mapRingHom (starRingEquiv : Quaternion ℝ ≃+* (Quaternion ℝ)ᵐᵒᵖ).toRingHom)

/-- The conjugate polynomial `p̄`. -/
noncomputable def conj (p : (Quaternion ℝ)[X]) : (Quaternion ℝ)[X] := unop (σ p)

theorem coeff_conj (p : (Quaternion ℝ)[X]) (n : ℕ) : (conj p).coeff n = star (p.coeff n) := by
  have h := coeff_opRingEquiv (σ p) n
  have h2 : opRingEquiv (Quaternion ℝ) (σ p) =
      p.map (starRingEquiv : Quaternion ℝ ≃+* (Quaternion ℝ)ᵐᵒᵖ).toRingHom := by
    simp [σ]
  rw [h2, coeff_map] at h
  exact op_injective (by change op ((unop (σ p)).coeff n) = _; rw [← h]; rfl)

theorem conj_mul (p q : (Quaternion ℝ)[X]) : conj (p * q) = conj q * conj p := by
  simp [conj, map_mul]

theorem conj_conj (p : (Quaternion ℝ)[X]) : conj (conj p) = p := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
  rw [coeff_conj, coeff_conj, star_star]

/-- **`ℍ[X]` has central norms**: `p · p̄` is a nonzero polynomial with real coefficients. -/
theorem hasCentralNorm : CentralNormFPF.HasCentralNorm (Quaternion ℝ)[X] := by
  intro p hp
  refine ⟨conj p, mul_ne_zero hp ?_, ?_⟩
  · intro h0
    apply hp
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
    have := coeff_conj p n
    rw [h0, coeff_zero] at this
    rw [coeff_zero, ← star_star (p.coeff n), ← this, star_zero]
  · have hself : conj (p * conj p) = p * conj p := by rw [conj_mul, conj_conj]
    have hreal : ∀ n, (p * conj p).coeff n = (((p * conj p).coeff n).re : Quaternion ℝ) :=
      fun n => Quaternion.star_eq_self.mp (by rw [← coeff_conj, hself])
    rw [Semigroup.mem_center_iff]
    intro r
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
    rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hreal x.1]
    exact (Quaternion.coe_commutes _ _).symm

end R_198

/-- **`RING_000198 = ℍ[X]` is left finitely pseudo-Frobenius** (`PROP_000079`, DART side `2`):
a left PID domain in which every nonzero `p` has the nonzero central multiple `p p̄`
(`CentralNormFPF.P_79_left`). -/
@[dart_ring_property]
theorem P_79_left_R_198 : P_79.left R_198 := by
  obtain ⟨h1, h2⟩ := P_65_left_R_198
  have : IsDomain (Quaternion ℝ)[X] := h1
  have : IsPrincipalIdealRing (Quaternion ℝ)[X] := h2
  exact CentralNormFPF.P_79_left (R := (Quaternion ℝ)[X]) R_198.hasCentralNorm

end DartLean
