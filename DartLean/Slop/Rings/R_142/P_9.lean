module

public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.Rings.R_142.Structure

@[expose] public section

namespace DartLean

/-- **`PROP_000009` (prime) holds for `RING_000142`** (`R_93 ⊗_ℚ R_93`), a cell DART leaves blank.

By density (`R_142.exists_mul_mul_eq_Pelt_zero`) pick `a x b = ε₀ = a' y b'` for nonzero `x, y`;
then `a · x (b a') y · b' = ε₀² = ε₀ ≠ 0`, so `x R y ≠ 0`. -/
@[dart_ring_property]
theorem P_9_R_142 : P_9 R_142 := by
  intro x y hxy
  by_contra hne
  push Not at hne
  obtain ⟨a, b, hab⟩ := R_142.exists_mul_mul_eq_Pelt_zero hne.1
  obtain ⟨a', b', hab'⟩ := R_142.exists_mul_mul_eq_Pelt_zero hne.2
  apply R_142.Pelt_ne_zero 0 0
  calc R_142.Pelt 0 0 = (a * x * b) * (a' * y * b') := by rw [hab, hab', R_142.Pelt_mul_Pelt]
    _ = a * (x * (b * a') * y) * b' := by noncomm_ring
    _ = 0 := by rw [hxy, mul_zero, zero_mul]

end DartLean
