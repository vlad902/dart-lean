module

public import DartLean.Slop.Rings.R_151.Dimension
public import DartLean.Slop.Rings.R_151.Properties
public import DartLean.Slop.Rings.R_151.P_79
public import DartLean.Slop.Rings.R_151.P_141
public import DartLean.Slop.Dimension.AlephOneBooleanIdeal
public import DartLean.Slop.RingTheorems.T_100034
public import DartLean.Slop.RingTheorems.T_100384
public import DartLean.Slop.RingTheorems.T_100603
public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric

@[expose] public section

/-! # `DIM_000004` for `RING_000151`: `gl.dim 𝔸_ℚ = alephIndex 𝔠 + 2`

`x = (1; ϖ_v)_v` is a non-zero-divisor of `𝔸_ℚ` (`R_151.x_mem`) and
`𝔸_ℚ / x𝔸_ℚ ≅ ∏_p 𝔽_p / ⊕_p 𝔽_p`.  Partitioning the finite places into infinitely many infinite
sets `N_k`, the adeles `(0; χ_{⋃_{k ∈ T} N_k})` (`R_151.e`) form a Boolean family whose singletons
avoid `x𝔸_ℚ`.  With `w.gl.dim 𝔸_ℚ = 1` and `#𝔸_ℚ = 𝔠`, `globalDimension_eq_of_family`
(B. L. Osofsky, *Homological dimension and cardinality*, Trans. Amer. Math. Soc. 151 (1970)
641–649, Prop. 5 and Theorem A; Kaplansky's Theorem C; B. L. Osofsky, *Upper bounds on homological
dimensions*, Nagoya Math. J. 32 (1968) 315–322, Cor. 1.6) gives `gl.dim 𝔸_ℚ = alephIndex 𝔠 + 2`.

`w.gl.dim 𝔸_ℚ = 1`: `𝔸_ℚ` is commutative, reduced (`P_10_R_151`) and FPF (`P_79_left_R_151`),
hence semihereditary (`T_100603`), and it is not von Neumann regular (`T_100384` with
`not_P_141_R_151`), so `T_100034` applies. -/

namespace DartLean

/-- `w.gl.dim 𝔸_ℚ = 1`. -/
theorem R_151.weakGlobalDim_eq : weakGlobalDim R_151 = 1 := by
  have hc : P_1 R_151 := (inferInstance : IsMulCommutative R_151)
  refine T_100034 R_151 ⟨(T_100603 ⟨hc, P_10_R_151, P_79_left_R_151⟩).1.1, fun h14 ↦ ?_⟩
  exact not_P_141_R_151 (T_100384 ⟨hc, h14⟩)

open R_151 in
/-- **`DIM_000004` (left) for `RING_000151`: `gl.dim 𝔸_ℚ = alephIndex 𝔠 + 2`.** -/
@[dart_ring_fact]
theorem R_151_globalDimension_eq :
    globalDimension.{0} R_151 =
      ((alephIndexENat Cardinal.continuum.{0} + 2 : ℕ∞) : WithBot ℕ∞) := by
  rw [globalDimension_eq_of_ringEquiv R_151.equiv]
  exact globalDimension_eq_of_family x_mem e e_inter e_empty e_singleton_notMem
    ((WeakGlobalDimSymm.weakGlobalDim_eq_of_ringEquiv R_151.equiv).symm.trans
      R_151.weakGlobalDim_eq).le
    (R_151.equiv.toEquiv.cardinal_eq.symm.trans R_151_card_eq).le

end DartLean
