module

public import DartLean.Slop.MonoidAlgebra.MonoidAlgebraChain
public import DartLean.Slop.Completion.IdempotentRadicalComplete

@[expose] public section

universe u

open IsLocalRing AddMonoidAlgebra

namespace DartLean

namespace MonoidAlgebraChain

/-! # Monoid-algebra quotients with a *halvable* exponent monoid have idempotent radical

`RING_000047` and `RING_000051` are both quotients `R = k[M]/I` of a monoid algebra whose
augmentation ideal is nil, so `R` is local with `𝔪 = π(augmentation ideal)`, and every nonzero
`z ∈ R` is `π(Xᵃ) · unit` (`exists_single_mul_unit`).  If in addition **every nonzero exponent is
a sum of two equal nonzero exponents** (`a = b + b`; true for the dyadic rationals and for
`ℝ≥0`), then `Xᵃ = Xᵇ · Xᵇ ∈ 𝔪²`, so `𝔪 = 𝔪²`.

Combined with `not_P_143_of_maximalIdeal_le_sq` this is DART's *"the radical is idempotent,
therefore the completion is `R/M`, not `R`"* reason for `PROP_000143`, as a reusable lemma. -/

variable {k M R : Type u} [CommRing k] [AddCommMonoid M] [LinearOrder M] [CommRing R]

/-- A monomial with nonzero exponent has vanishing constant coefficient, hence is nilpotent in
any quotient with nil augmentation ideal. -/
theorem isNilpotent_single_of_ne_zero (π : AddMonoidAlgebra k M →+* R)
    (hnil : ∀ g : AddMonoidAlgebra k M, g.coeff 0 = 0 → IsNilpotent (π g))
    {b : M} (hb : b ≠ 0) : IsNilpotent (π (single b (1 : k))) :=
  hnil _ (by rw [coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hb)])

variable [IsLocalRing R]

/-- A monomial with nonzero exponent lies in the maximal ideal. -/
theorem single_mem_maximalIdeal (π : AddMonoidAlgebra k M →+* R)
    (hnil : ∀ g : AddMonoidAlgebra k M, g.coeff 0 = 0 → IsNilpotent (π g))
    {b : M} (hb : b ≠ 0) : π (single b (1 : k)) ∈ maximalIdeal R :=
  (mem_maximalIdeal _).mpr (isNilpotent_single_of_ne_zero π hnil hb).not_isUnit

/-- **The maximal ideal of `k[M]/I` is idempotent** when every nonzero exponent halves. -/
theorem maximalIdeal_le_sq (π : AddMonoidAlgebra k M →+* R)
    (hinv : ∀ c : k, c ≠ 0 → IsUnit c)
    (hadd : ∀ a b : M, a ≤ b → ∃ d : M, a + d = b)
    (hnil : ∀ g : AddMonoidAlgebra k M, g.coeff 0 = 0 → IsNilpotent (π g))
    (hπ : Function.Surjective π)
    (hhalf : ∀ a : M, a ≠ 0 → ∃ b : M, b ≠ 0 ∧ b + b = a) :
    maximalIdeal R ≤ maximalIdeal R ^ 2 := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact Ideal.zero_mem _
  obtain ⟨a₀, u, hu, rfl⟩ := exists_single_mul_unit π hinv hadd hnil hπ z hz0
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    rw [← one_def, map_one, one_mul] at hz
    exact ((mem_maximalIdeal _).mp hz) hu
  obtain ⟨b, hb, hbb⟩ := hhalf a₀ ha₀
  have hsq : π (single a₀ (1 : k)) = π (single b (1 : k)) * π (single b (1 : k)) := by
    rw [← map_mul, single_mul_single, hbb, one_mul]
  rw [hsq]
  refine Ideal.mul_mem_right u _ ?_
  rw [sq]
  exact Ideal.mul_mem_mul (single_mem_maximalIdeal π hnil hb) (single_mem_maximalIdeal π hnil hb)

/-- **`k[M]/I` is not complete local** (`PROP_000143` fails) when the exponents halve and the
maximal ideal is nonzero. -/
theorem not_P_143_of_halvable (π : AddMonoidAlgebra k M →+* R)
    (hinv : ∀ c : k, c ≠ 0 → IsUnit c)
    (hadd : ∀ a b : M, a ≤ b → ∃ d : M, a + d = b)
    (hnil : ∀ g : AddMonoidAlgebra k M, g.coeff 0 = 0 → IsNilpotent (π g))
    (hπ : Function.Surjective π)
    (hhalf : ∀ a : M, a ≠ 0 → ∃ b : M, b ≠ 0 ∧ b + b = a)
    (hne : maximalIdeal R ≠ ⊥) : ¬ P_143 R :=
  not_P_143_of_maximalIdeal_le_sq (maximalIdeal_le_sq π hinv hadd hnil hπ hhalf) hne

end MonoidAlgebraChain

end DartLean
