module

public import DartLean.Slop.Excellence.ExcellenceRulesBasic
public import DartLean.Slop.RingProperties.P_142.Def

@[expose] public section

namespace DartLean

/-! # A field direct factor makes a commutative ring J-0

If `e` is a nonzero idempotent of a commutative ring `R` such that `eR` is a field — spelled
elementwise: for every `a`, either `ae = 0` or `ae` divides `e` — then for every prime `P ∌ e`
the localization `R_P` is a field (every `a ∈ P` has `ae = 0`, since otherwise `e ∈ P`), hence a
regular local ring.  So `D(e)` is a nonempty (`1 - e` is a non-unit) open subset of the regular
locus, and `R` is J-0 (`PROP_000142`). -/

namespace FieldIdemJ0

variable {R : Type*} [CommRing R]

theorem isField_localization {e : R} (he : ∀ a : R, a * e = 0 ∨ ∃ y, a * e * y = e)
    (P : Ideal R) [P.IsPrime] (heP : e ∉ P) : IsField (Localization.AtPrime P) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq,
    ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P), Ideal.map_eq_bot_iff_le_ker]
  intro a ha
  rw [RingHom.mem_ker]
  rcases he a with h0 | ⟨y, hy⟩
  · exact (IsLocalization.map_eq_zero_iff P.primeCompl _ a).mpr ⟨⟨e, heP⟩, by
      change e * a = 0; rw [mul_comm]; exact h0⟩
  · exact absurd (hy ▸ P.mul_mem_right y (P.mul_mem_right e ha)) heP

theorem mem_regularLocus {e : R} (he : ∀ a : R, a * e = 0 ∨ ∃ y, a * e * y = e)
    (P : PrimeSpectrum R) (heP : e ∉ P.asIdeal) : P ∈ regularLocus R :=
  ExcellenceRulesBasic.isRegularLocalRing_of_isField (isField_localization he P.asIdeal heP)

/-- **A commutative ring with a field direct factor is J-0.** -/
theorem P_142_of_idem {e : R} (hidem : IsIdempotentElem e) (he0 : e ≠ 0)
    (he : ∀ a : R, a * e = 0 ∨ ∃ y, a * e * y = e) : P_142 R := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R
  refine ⟨PrimeSpectrum.basicOpen e, PrimeSpectrum.isOpen_basicOpen, ?_,
    fun P hP => mem_regularLocus he P hP⟩
  have hne : Ideal.span {1 - e} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    apply he0
    have : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hidem.eq, sub_self]
    obtain ⟨u, hu'⟩ := hu
    calc e = e * (1 - e) * ↑u⁻¹ := by rw [← hu', mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [this, zero_mul]
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  refine ⟨⟨M, hM.isPrime⟩, fun heM => ?_⟩
  have h1 : (1 - e) ∈ M := hle (Ideal.mem_span_singleton_self _)
  exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using M.add_mem heM h1))

end FieldIdemJ0

end DartLean
