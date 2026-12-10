module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Injectivity.MininjectiveArtinian
public import DartLean.Slop.Rings.R_195.Socle

@[expose] public section

namespace DartLean

open MulOpposite R_195

namespace R_195

/-- The two left-socle generators have the same left annihilator: `x * E₀₃ = (a mod 2) E₀₃` and
`x * E₀₁ = (a mod 2) E₀₁`. -/
theorem mul_E01_eq_zero_of_mul_E03_eq_zero {x : R_195} (h : x * E03 = 0) : x * E01 = 0 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
  rw [E03, e195_mul] at h
  have h' := congrArg sd h
  simp at h'
  rw [E01, e195_mul]
  simp only [mul_zero, mul_one, add_zero, h']
  exact e195_zero.symm

end R_195

/-- **`RING_000195` is not left mininjective** (`PROP_000179`): `R E₀₃` is a minimal left ideal and
`l(E₀₃) = {x : a(x) even} = l(E₀₁)`, but `E₀₁ ∉ E₀₃ R`, since every element of `E₀₃ R` has
vanishing `(0,1)` entry. -/
@[dart_ring_property]
theorem not_P_179_left_R_195 : ¬ P_179.left R_195 := by
  intro h
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 h E03 E01 isAtom_span_E03
    fun x hx => mul_E01_eq_zero_of_mul_E03_eq_zero hx
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective c
  rw [E03, E01, e195_mul] at hc
  have := congrArg sb hc
  simp at this

/-- **`RING_000195` is not right mininjective** (`PROP_000179`): `E₀₃ R` is a minimal right ideal and
`r(E₀₃) = {x : z(x) = 0} ⊆ r(E₁₃)`, but `E₁₃ ∉ R E₀₃`, since every element of `R E₀₃` has
vanishing `(1,3)` entry. -/
@[dart_ring_property]
theorem not_P_179_right_R_195 : ¬ P_179.right R_195 := by
  intro h
  obtain ⟨c, hc⟩ := MinInjArtinian.exists_eq_mul_of_P_179_right h E03 E13
    isAtom_span_op_E03 fun x hx => by
    obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective x
    rw [E03, e195_mul] at hx
    have h1 := congrArg sd hx
    simp at h1
    rw [E13, e195_mul]
    simp only [zero_mul, Int.cast_zero, add_zero, one_mul, h1]
    exact e195_zero.symm
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective c
  rw [E03, E13, e195_mul] at hc
  have := congrArg sv hc
  simp at this

end DartLean
