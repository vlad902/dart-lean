module

public import DartLean.Slop.Rings.R_169.P_142
public import DartLean.Slop.Excellence.NotJ2Constructions

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

open R_169

/-- The generic point `ℚγ` (the nilradical) is a regular point: `b₁ ∉ ℚγ` kills `ℚγ`, so `R_{ℚγ}`
is a field. -/
theorem generic_mem_regularLocus :
    (⟨Ideal.span ({γ_R169} : Set R_169), isPrime_span_γ⟩ : PrimeSpectrum R_169) ∈
      regularLocus R_169 := by
  refine NilKernel.mem_regularLocus_of_forall_exists_mul_eq_zero _ fun x hx => ?_
  refine ⟨π_169 (X (.b 1)), fun h => ?_, ?_⟩
  · rw [← F_eq_zero_iff, F_b] at h
    exact X_ne_zero _ h
  · obtain ⟨c, rfl⟩ := mem_span_γ.mp hx
    rw [mul_left_comm, mul_γ, ε_b, map_zero, zero_mul, mul_zero]

end R_169

/-- **`RING_000169` is not J-1** (`PROP_000141`): the generic point `ℚγ` is regular, but every
basic open neighbourhood `D(b)` of it (`b ∉ ℚγ`, i.e. `F b ≠ 0`) contains a singular prime
(`R_169.exists_singular_avoiding`). -/
@[dart_ring_property]
theorem not_P_141_R_169 : ¬ P_141 R_169 := by
  rintro ⟨_, h⟩
  refine NotJ2.not_isOpen_regularLocus_of_forall (B := R_169) _ R_169.generic_mem_regularLocus
    (fun b hb => ?_) h
  obtain ⟨q, hbq, hq⟩ := R_169.exists_singular_avoiding (by
    rwa [Ne, R_169.F_eq_zero_iff])
  exact ⟨q, hq, hbq⟩

end DartLean
