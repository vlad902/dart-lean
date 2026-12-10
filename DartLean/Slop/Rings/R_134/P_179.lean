module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Injectivity.MininjectiveArtinian
public import DartLean.Slop.Rings.R_134.P_107
import DartLean.Slop.Rings.R_134.GlobalDim

@[expose] public section

namespace DartLean

open MulOpposite

/-- **`RING_000134` is left mininjective** (`PROP_000179`): the only minimal left ideal is
`R z = {0, z}`, `z = a + b`.  If `l(z) ⊆ l(w)`, then since `(c + 1) z = 0` we get
`(c + 1) w = 0`, so `toPoly w = 0`, `w ∈ N`, and `(c + 1) w = (wₐ + w_b) z = 0` forces
`wₐ = w_b`, i.e. `w ∈ {0, z} = z · 𝔽₂`. -/
@[dart_ring_property]
theorem P_179_left_R_134 : P_179.left R_134 := by
  rw [P_179_left_iff_elementwise]
  intro k hk w hw
  have hkz : k = R_134.z := by
    have hk' := R_134.eq_span_z_of_isAtom hk
    have hmem : k ∈ (Ideal.span {R_134.z} : Ideal R_134) := hk' ▸ Ideal.mem_span_singleton_self k
    rcases R_134.mem_span_z hmem with h | h
    · exact absurd (by rw [h]; simp) hk.1
    · exact h
  subst hkz
  have h0 : (R_134.c + 1) * R_134.z = 0 := by
    rw [R_134.c_add_one_mul_of_mem_N R_134.z_mem_N, R_134.coA_z, R_134.coB_z,
      show (1 + 1 : ZMod 2) = 0 by decide, map_zero, zero_mul]
  have h1 : (R_134.c + 1) * w = 0 := hw _ h0
  have hp : R_134.toPoly w = 0 := by
    have := congrArg R_134.toPoly h1
    rw [map_mul, R_134.toPoly_c_add_one, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left R_134.X_add_one_ne_zero
  have hwN : w ∈ R_134.N := R_134.mem_N_of_toPoly_eq_zero hp
  rw [R_134.c_add_one_mul_of_mem_N hwN] at h1
  have h2 := congrArg R_134.coA h1
  rw [R_134.coA_algebraMap_mul, R_134.coA_z, map_zero, mul_one] at h2
  refine ⟨algebraMap (ZMod 2) R_134 (R_134.coA w), R_134.N_ext hwN ?_ ?_ ?_⟩
  · rw [← Algebra.commutes]; exact R_134.algebraMap_mul_mem_N _ R_134.z_mem_N
  · rw [← Algebra.commutes, R_134.coA_algebraMap_mul, R_134.coA_z, mul_one]
  · rw [← Algebra.commutes, R_134.coB_algebraMap_mul, R_134.coB_z, mul_one]
    exact (CharTwo.add_eq_zero.mp h2).symm

/-- **`RING_000134` is not right mininjective** (`PROP_000179`): `z R = {0, z}` is a minimal right
ideal and `r(z) = {x : χ₀ x = 0} ⊆ r(a)`, but `a ∉ R z`, since `y z = χ₁(y) z ∈ {0, z}`. -/
@[dart_ring_property]
theorem not_P_179_right_R_134 : ¬ P_179.right R_134 := by
  intro h
  obtain ⟨y, hy⟩ := MinInjArtinian.exists_eq_mul_of_P_179_right h R_134.z R_134.a
    (R_134.isAtom_span_op R_134.z_mem_N R_134.z_ne_zero) fun x hx => by
    have hχ : R_134.χ₀ x = 0 := by
      rw [R_134.N_mul' R_134.z_mem_N] at hx
      have := congrArg R_134.coA hx
      rwa [R_134.coA_algebraMap_mul, R_134.coA_z, map_zero, mul_one] at this
    rw [R_134.N_mul' R_134.a_mem_N, hχ, map_zero, zero_mul]
  have h1 := congrArg R_134.coA hy
  have h2 := congrArg R_134.coB hy
  rw [R_134.mul_z, R_134.coA_algebraMap_mul, R_134.coA_z, R_134.coA_a] at h1
  rw [R_134.mul_z, R_134.coB_algebraMap_mul, R_134.coB_z, R_134.coB_a] at h2
  rw [mul_one] at h1 h2
  exact one_ne_zero (h1.trans h2.symm)

end DartLean
