module

public import DartLean.Slop.Rings.R_192.Def

@[expose] public section

namespace DartLean

/-! # The Magnus algebra `RING_000192` is separated

The canonical map `R_192.ofFree : ℚ⟨X, Y⟩ →ₐ[ℚ] ℚ⟪X, Y⟫` into the `(X,Y)`-adic completion is
**injective**, because its kernel is `⋂ₙ (X,Y)ⁿ` and `(X,Y)ⁿ` consists exactly of the series
supported in degrees `≥ n` (`FA.lowDeg_of_mem_augIdeal_pow`), so only `0` survives
(`FA.eq_zero_of_lowDeg`) — i.e. the completion is separated.  Hence `RING_000165 = ℚ⟨X, Y⟩` is
a subring of `RING_000192`. -/

/-- **The Magnus algebra is separated**: `ℚ⟨X, Y⟩ → ℚ⟪X, Y⟫` is injective, so `RING_000165` really
is a subring of `RING_000192`. -/
theorem R_192.ofFree_injective : Function.Injective R_192.ofFree := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  refine FA.eq_zero_of_lowDeg fun n => ?_
  have hquot : R_192.mkQuot n a = 0 := by
    have h := congrArg (fun f => R_192.coeff f n) ha
    simpa using h
  exact FA.lowDeg_of_mem_augIdeal_pow (Ideal.Quotient.eq_zero_iff_mem.mp hquot)

end DartLean
