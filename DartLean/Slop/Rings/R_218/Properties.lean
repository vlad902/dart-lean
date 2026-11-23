module

public import DartLean.Slop.Rings.R_218.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraStar
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraFun
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraUniform

@[expose] public section

/-! # `R_218 = 𝔽₂[D₄]`: ring-property facts -/

namespace DartLean

section

@[dart_ring_property]
theorem P_43_R_218 : P_43 R_218 := by
  dsimp [P_43]
  exact Finite.of_fintype R_218

end

section

/-- `PROP_000105` (left; uniform) for `RING_000218`: a local group algebra of a finite group over
a field is quasi-Frobenius with simple essential socle (`GroupAlgebraUniform`). -/
@[dart_ring_property]
theorem P_105_left_R_218 : P_105.left R_218 :=
  GroupAlgebraUniform.P_105_left_monoidAlgebra (ZMod 2) (DihedralGroup 4)

/-- `PROP_000163` (involutive) for `RING_000218`: `g ↦ g⁻¹`. -/
@[dart_ring_property]
theorem P_163_R_218 : P_163 R_218 := P_163_monoidAlgebra (ZMod 2) (DihedralGroup 4)

end

namespace R_218.Aux

open GroupAlgebraFun DihedralGroup

/-! ### Explicit computations in `𝔽₂[D₄]`

Elements are written as coefficient vectors (`GroupAlgebraFun.ofFun`), so products are
convolutions and every identity below is a finite `decide`.  Notation: `ρ = r 1`, `t = sr 0`. -/

/-- The coefficient vector of `1 + t`. -/
def u : DihedralGroup 4 → ZMod 2 := delta 1 + delta (sr 0)

/-- The coefficient vector of `ρ`. -/
def vρ : DihedralGroup 4 → ZMod 2 := delta (r 1)

theorem ofFun_zero : ofFun (0 : DihedralGroup 4 → ZMod 2) = 0 :=
  ext_coeff fun _ => rfl

theorem ofFun_ne_zero {f : DihedralGroup 4 → ZMod 2} (hf : f ≠ 0) : ofFun f ≠ 0 :=
  fun h => hf (ofFun_inj (h.trans ofFun_zero.symm))

theorem conv_u_u : conv u u = 0 := by decide +kernel

/-- `(1 + t)² = 0`. -/
theorem one_add_t_sq : ofFun u * ofFun u = 0 := by rw [ofFun_mul, conv_u_u, ofFun_zero]

/-- `((ρ(1+t))ρ)(1+t) ≠ 0`. -/
theorem conv_ρ_u_ρ_u : conv (conv (conv vρ u) vρ) u ≠ 0 := by decide +kernel

end R_218.Aux

section

open GroupAlgebraFun R_218.Aux

/-- `PROP_000084` (every left ideal two-sided) fails on the **left** for `RING_000218`, DART's
reason: `ρ + ρt = ρ(1+t) ∈ R(1+t)` but `(ρ + ρt)ρ ∉ R(1+t)`; indeed every `y ∈ R(1+t)` has
`y(1+t) = 0` since `(1+t)² = 0`, while `(ρ(1+t)ρ)(1+t) ≠ 0`. -/
@[dart_ring_property]
theorem not_P_84_left_R_218 : ¬ P_84.left R_218 := by
  intro h
  let I : Ideal A := Ideal.span {ofFun u}
  have hy : (ofFun vρ * ofFun u : A) ∈ I := Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hyρ : (ofFun vρ * ofFun u * ofFun vρ : A) ∈ I := (h I).mul_mem_of_left _ hy
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hyρ
  have h0 : (ofFun vρ * ofFun u * ofFun vρ : A) * ofFun u = 0 := by
    rw [← hc, mul_assoc, one_add_t_sq, mul_zero]
  rw [ofFun_mul, ofFun_mul, ofFun_mul] at h0
  exact ofFun_ne_zero conv_ρ_u_ρ_u h0

end

end DartLean
