module

public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Framework.LocalFamilyProducts

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # Local rings with idempotent maximal ideal are analytically normal

If `𝔪 = 𝔪²` in a commutative local ring `R`, the `𝔪`-adic filtration is constant, so the
completion is `R ⧸ 𝔪` (`adicCompletionEquivQuotientOfIdempotent`), a field, hence a normal ring.
Under DART's literal definition of `PROP_000119` (no Noetherian clause) `R` is then analytically
normal, and therefore analytically unramified (`P_120`). -/

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **`𝔪 = 𝔪²` ⟹ the `𝔪`-adic completion is a normal ring** (it is the residue field). -/
theorem isNormalRing_adicCompletion_of_maximalIdeal_le_sq
    (h : maximalIdeal R ≤ maximalIdeal R ^ 2) :
    IsNormalRing (AdicCompletion (maximalIdeal R) R) := by
  have hmul : maximalIdeal R * maximalIdeal R = maximalIdeal R :=
    le_antisymm Ideal.mul_le_right (by rw [← sq]; exact h)
  exact DartLean.IsNormalRing.of_ringEquiv' (adicCompletionEquivQuotientOfIdempotent _ hmul).symm
    isNormalRing_quotient_maximalIdeal

/-- **A commutative local ring with `𝔪 = 𝔪²` is analytically normal** (`PROP_000119`). -/
theorem P_119_of_maximalIdeal_le_sq (h : maximalIdeal R ≤ maximalIdeal R ^ 2) : P_119 R :=
  ⟨inferInstance, inferInstance, isNormalRing_adicCompletion_of_maximalIdeal_le_sq h⟩

end DartLean
