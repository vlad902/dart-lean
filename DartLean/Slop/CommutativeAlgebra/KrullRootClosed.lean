module

public import DartLean.Slop.RingProperties.P_130.Def

@[expose] public section

universe u

namespace DartLean

/-! # Square-root-closed domains are never Krull domains

A *Krull* domain `R` is, by `IsKrullDomainPred`, one whose localizations at height-one primes are
DVRs, which is realized as the intersection of those DVRs inside `Frac R`, and in which every
nonzero element lies in only finitely many height-one primes.

If every element of `R` is a square, then every prime `P` satisfies `P ≤ P²` (write `x = y·y`;
primality puts `y ∈ P`), so **no** localization `R_P` can be a DVR: its maximal ideal `M` would be
principal, nonzero, and satisfy `M ≤ M²`, forcing its generator to be a unit.  And if `R` has *no*
height-one prime at all, clause 2 of `IsKrullDomainPred` becomes vacuous in its hypothesis and
therefore says `R → Frac R` is surjective, i.e. `R` is a field.

So a square-root-closed domain that is not a field is not a Krull domain.  This is DART's own
reason for `RING_000033 × PROP_000130`: *"elements admit `n`-th roots, and the same is true for
localizations, so no localization is a DVR"*. -/

section

variable {R : Type u} [CommRing R]

/-- If every element of `R` is a square then every prime ideal satisfies `P ≤ P²`. -/
theorem prime_le_sq_of_forall_exists_sq (hsq : ∀ x : R, ∃ y : R, y * y = x)
    (P : Ideal R) (hP : P.IsPrime) : P ≤ P ^ 2 := by
  intro x hx
  obtain ⟨y, hy⟩ := hsq x
  have hyP : y ∈ P := by
    rcases hP.mem_or_mem (show y * y ∈ P from hy ▸ hx) with h | h <;> exact h
  rw [sq, ← hy]
  exact Ideal.mul_mem_mul hyP hyP

end

section

variable {R : Type u} [CommRing R] [IsDomain R]

/-- A local domain whose maximal ideal `M` is principal and satisfies `M ≤ M²` is a field.
(The generator divides itself squared, hence is a unit or zero.) -/
theorem isField_of_maximalIdeal_le_sq [IsLocalRing R] [IsPrincipalIdealRing R]
    (h : IsLocalRing.maximalIdeal R ≤ IsLocalRing.maximalIdeal R ^ 2) : IsField R := by
  obtain ⟨π, hπ⟩ := Submodule.IsPrincipal.principal (IsLocalRing.maximalIdeal R)
  have hπ' : IsLocalRing.maximalIdeal R = Ideal.span ({π} : Set R) := hπ
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, hπ', Ideal.span_singleton_eq_bot]
  by_contra hne
  have hmem : π ∈ Ideal.span ({π} : Set R) ^ 2 := by
    rw [← hπ']
    exact h (by rw [hπ']; exact Ideal.mem_span_singleton_self π)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h0 : π * (1 - π * c) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← sq, ← hc]; ring
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact hne h1
  · have hu : IsUnit π := isUnit_iff_exists_inv.mpr ⟨c, by linear_combination -h1⟩
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (by rw [hπ', Ideal.span_singleton_eq_top]; exact hu)

/-- **A square-root-closed domain that is not a field is not a Krull domain.** -/
theorem not_isKrullDomainPred_of_forall_exists_sq (hnf : ¬ IsField R)
    (hsq : ∀ x : R, ∃ y : R, y * y = x) : ¬ IsKrullDomainPred R := by
  rintro ⟨h1, h2, -⟩
  by_cases hP : ∃ P : Ideal R, P.IsPrime ∧ P.height = 1
  · -- there is a height-one prime: its localization would be a DVR with `M ≤ M²`
    obtain ⟨P, hPp, hPh⟩ := hP
    have : P.IsPrime := hPp
    have hdvr := h1 P hPp hPh
    have hmax : Ideal.map (algebraMap R (Localization.AtPrime P)) P
        = IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
      IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)
    have hle : IsLocalRing.maximalIdeal (Localization.AtPrime P)
        ≤ IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ 2 := by
      rw [← hmax, ← Ideal.map_pow]
      exact Ideal.map_mono (prime_le_sq_of_forall_exists_sq hsq P hPp)
    exact IsDiscreteValuationRing.not_isField (Localization.AtPrime P)
      (isField_of_maximalIdeal_le_sq hle)
  · -- no height-one prime: clause 2 makes `R → Frac R` surjective, i.e. `R` is a field
    replace hP : ∀ Q : Ideal R, Q.IsPrime → Q.height ≠ 1 := fun Q hQ hh => hP ⟨Q, hQ, hh⟩
    refine hnf ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro a ha
    have hinj := IsFractionRing.injective R (FractionRing R)
    have hane : algebraMap R (FractionRing R) a ≠ 0 := fun h =>
      ha (hinj (by rw [h, map_zero]))
    obtain ⟨r, hr⟩ := h2 (algebraMap R (FractionRing R) a)⁻¹
      (fun Q hQ hh => absurd hh (hP Q hQ))
    exact ⟨r, hinj (by rw [map_mul, hr, map_one, mul_inv_cancel₀ hane])⟩

end

end DartLean
