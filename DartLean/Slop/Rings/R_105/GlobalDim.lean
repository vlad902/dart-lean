module

public import DartLean.Slop.Rings.R_105.Dimension
public import DartLean.Slop.Rings.R_105.Properties
public import DartLean.Slop.Dimension.AlephOneBooleanIdeal
public import DartLean.Slop.RingTheorems.T_100034
public import DartLean.Slop.RingTheorems.T_100384
public import DartLean.Slop.RingTheorems.T_100603

@[expose] public section

/-! # `DIM_000004` for `RING_000105`: `gl.dim Ẑ = alephIndex 𝔠 + 2`

`x = (p)_p` is a non-zero-divisor of `Ẑ = ∏_p ℤ_p` (`R_105.xp_mem`) and `Ẑ / xẐ ≅ ∏_p 𝔽_p`
carries the Boolean family of coordinate indicators (`R_105.ind`), whose singletons avoid `xẐ`.
Osofsky's Prop. 5 makes it a nice family of size `𝔠` in `Ẑ / xẐ`; Theorem A there plus Kaplansky's
first change of rings (Theorem C) give `gl.dim Ẑ ≥ alephIndex 𝔠 + 2`, and Osofsky's upper bound
(B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32 (1968) 315–322,
Cor. 1.6) with `w.gl.dim Ẑ = 1` and `#Ẑ = 𝔠` gives the matching upper bound
(`globalDimension_eq_of_quotient`).  So `gl.dim Ẑ = n + 2` when `2^ℵ₀ = ℵₙ`, `∞` when
`2^ℵ₀ ≥ ℵ_ω`.

`w.gl.dim Ẑ = 1`: `Ẑ` is commutative, reduced and FPF (`P_79_left_R_105`), hence semihereditary
(`T_100603`), and it is not von Neumann regular (`T_100384` with `not_P_141_R_105`), so
`T_100034` applies. -/

namespace DartLean

open Cardinal

/-- `w.gl.dim Ẑ = 1`. -/
theorem R_105.weakGlobalDim_eq : weakGlobalDim R_105 = 1 := by
  have hc : P_1 R_105 := (inferInstance : IsMulCommutative R_105)
  have hred : P_10 R_105 := show IsReduced (∀ p : Nat.Primes, ℤ_[(p : ℕ)]) from inferInstance
  refine T_100034 R_105 ⟨(T_100603 ⟨hc, hred, P_79_left_R_105⟩).1.1, fun h14 ↦ ?_⟩
  exact not_P_141_R_105 (T_100384 ⟨hc, h14⟩)

open R_105 in
/-- **`DIM_000004` (left) for `RING_000105`: `gl.dim Ẑ = alephIndex 𝔠 + 2`.** -/
@[dart_ring_fact]
theorem R_105_globalDimension_eq :
    globalDimension.{0} R_105 = ((alephIndexENat Cardinal.continuum.{0} + 2 : ℕ∞) : WithBot ℕ∞) :=
  globalDimension_eq_of_family xp_mem ind ind_inter ind_empty ind_singleton_notMem
    R_105.weakGlobalDim_eq.le R_105_card_eq.le

end DartLean
