module

public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.Slop.Endomorphism.EndPrimitive
public import DartLean.Slop.Rings.R_174.P_162

@[expose] public section

namespace DartLean

/-- `RING_000174` ($RCFM_\omega(\mathbb Q)$) is **left primitive** (`PROP_000074`,
`has_on_left = true`).

DART's reason: *"$\bigoplus \mathbb Q$ remains a faithful simple module"*.  Every rank-one matrix
is row *and* column finite, so `R_174` contains all of them and `V = ℕ →₀ ℚ` is a faithful simple
left `R_174`-module. -/
@[dart_ring_property]
theorem P_74_left_R_174 : P_74.left R_174 :=
  EndFinsupp.P_74_left_of_rankOne R_174.toEnd R_174.toEnd_injective R_174.rankOne_mem_range

/-- `RING_000174` is **right primitive** (`PROP_000074`, `has_on_right = true`): transposition is
an anti-automorphism of `RCFM_ω(ℚ)`, so the two sides agree. -/
theorem P_74_R_174_right : P_74.right R_174 :=
  (RingProperty.left_iff_right_of_antiAutomorphic P_162_R_174).mp P_74_left_R_174

end DartLean
