module

public import DartLean.Slop.Endomorphism.EndFullyPrime
public import DartLean.Slop.Rings.R_15.Def

@[expose] public section

namespace DartLean

/-- **`PROP_000017` (fully prime) for `RING_000015`**, the full linear ring `End_ℚ(ℚ^{(ℕ)})`.
DART records `has_on_left = true` with the reason *"Both proper ideals are prime"* — the two
proper two-sided ideals being `0` and the finite-rank ideal.

`EndFullyPrime.P_17_moduleEnd` proves this for `End_K(V)` whenever `dim_K V = ℵ₀`, without
classifying the ideal lattice; here `Module.rank ℚ (ℕ →₀ ℚ) = ℵ₀` by `rank_finsupp_self`. -/
@[dart_ring_property]
theorem P_17_R_15 : P_17 R_15 :=
  EndFullyPrime.P_17_moduleEnd (K := ℚ) (V := ℕ →₀ ℚ) (by
    rw [rank_finsupp_self]
    simp)

end DartLean
