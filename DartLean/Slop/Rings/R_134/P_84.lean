module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.Rings.R_134.Structure

/-! # `R_134` and `P_84`

`R_134.N_mul_eq_zero_or_self` (`n ∈ N → n*z = 0 ∨ n*z = n`).
-/

@[expose] public section

namespace DartLean

/-- Right multiplication by anything sends `n ∈ N` to `0` or to `n` itself. -/
theorem R_134.N_mul_eq_zero_or_self {n : R_134} (hn : n ∈ R_134.N) (z : R_134) :
    n * z = 0 ∨ n * z = n := by
  rw [R_134.N_mul hn]
  rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) ((R_134.toPoly z).coeff 0) with h | h <;>
    rw [h]
  · left; rw [map_zero, zero_mul]
  · right; rw [map_one, one_mul]

/-- `RING_000134` is not left duo (`PROP_000084`): the left ideal `R c` contains `c`, but
`c · a = b ∉ R c`. -/
@[dart_ring_property]
theorem not_P_84_left_R_134 : ¬ P_84.left R_134 := by
  intro h
  have hI := h (Ideal.span {R_134.c})
  have hb : R_134.c * R_134.a ∈ Ideal.span {R_134.c} :=
    Ideal.mul_mem_right R_134.a _ (Ideal.mem_span_singleton_self _)
  rw [R_134.c_mul_a, Ideal.mem_span_singleton'] at hb
  obtain ⟨r, hr⟩ := hb
  have h1 : R_134.toPoly r = 0 := by
    have := congrArg R_134.toPoly hr
    rw [map_mul, R_134.toPoly_c, R_134.toPoly_b] at this
    exact (mul_eq_zero.mp this).resolve_right Polynomial.X_ne_zero
  have h2 := R_134.N_mul (R_134.mem_N_of_toPoly_eq_zero h1) R_134.c
  rw [R_134.toPoly_c, Polynomial.coeff_X_zero, map_zero, zero_mul, hr] at h2
  exact R_134.b_ne_zero h2

/-- `RING_000134` is not right duo (`PROP_000084`): the right ideal `𝔽₂ a` is not stable under
left multiplication by `c` (`c · a = b`). -/
@[dart_ring_property]
theorem not_P_84_right_R_134 : ¬ P_84.right R_134 := by
  intro h
  have hI := h (Ideal.span {MulOpposite.op R_134.a})
  have hb : MulOpposite.op R_134.a * MulOpposite.op R_134.c ∈
      Ideal.span {MulOpposite.op R_134.a} :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [← MulOpposite.op_mul, R_134.c_mul_a, Ideal.mem_span_singleton'] at hb
  obtain ⟨r, hr⟩ := hb
  obtain ⟨r, rfl⟩ := MulOpposite.op_surjective r
  rw [← MulOpposite.op_mul, MulOpposite.op_inj] at hr
  rcases R_134.N_mul_eq_zero_or_self R_134.a_mem_N r with h2 | h2
  · exact R_134.b_ne_zero (hr ▸ h2)
  · exact R_134.a_ne_b (h2 ▸ hr)

end DartLean
