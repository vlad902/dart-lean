module

public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.Rings.R_181.Nilpotent

@[expose] public section

namespace DartLean

open BlockDoubling

/-- **`RING_000181` is an NI ring** (`PROP_000033`, DART's `has_on_left = true`): two elements of
`⟶lim T_{2^n}(ℚ)` live at a common level `n`, and in `T_{2^n}(ℚ)` nilpotency is exactly
"the diagonal vanishes" (`BlockDoubling.isNilpotent_tri_iff`) — a condition cut out by the kernel
of the ring homomorphism `utDiag`, hence closed under sums and under multiplication by anything on
either side. -/
@[dart_ring_property]
theorem P_33_R_181 : P_33 R_181 := by
  dsimp [P_33]
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    obtain ⟨n, A, B, rfl, rfl⟩ := R_181.exists_common a b
    rw [R_181.isNilpotent_ι_iff, isNilpotent_tri_iff] at ha hb
    rw [← map_add, R_181.isNilpotent_ι_iff, isNilpotent_tri_iff, map_add, ha, hb, add_zero]
  · intro a r ha
    obtain ⟨n, A, R', rfl, rfl⟩ := R_181.exists_common a r
    rw [R_181.isNilpotent_ι_iff, isNilpotent_tri_iff] at ha
    rw [← map_mul, R_181.isNilpotent_ι_iff, isNilpotent_tri_iff, map_mul, ha, mul_zero]
  · intro a r ha
    obtain ⟨n, A, R', rfl, rfl⟩ := R_181.exists_common a r
    rw [R_181.isNilpotent_ι_iff, isNilpotent_tri_iff] at ha
    rw [← map_mul, R_181.isNilpotent_ι_iff, isNilpotent_tri_iff, map_mul, ha, zero_mul]

end DartLean
