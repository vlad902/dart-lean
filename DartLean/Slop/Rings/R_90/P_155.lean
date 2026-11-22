module

public import DartLean.Slop.Rings.R_90.Elements
public import DartLean.Slop.Rings.R_62.P_155

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000090 = ℚ[x, y]/(x², xy)` is Armendariz (`PROP_000155`)

`R_90` is a subdirect product of two Armendariz rings: the ring homs
`toPoly_90 : R_90 → ℚ[y]` (`x ↦ 0`) and `toDual_90 : R_90 → ℚ[ε]` (`x ↦ ε`, `y ↦ 0`) are jointly
injective.  Indeed `toPoly_90 z = 0` puts `z` in `(x) = ℚ·x`, so `z = c·x`, and then
`toDual_90 z = c·ε` vanishes only for `c = 0`.  `ℚ[y]` is a domain and `ℚ[ε]` is a chain ring
(`R_62.P_155_dual`), both Armendariz; and a vanishing product `f g = 0` in `R_90[t]` maps to
vanishing products in both factors, so every `f_i g_j` dies in both, hence is `0`. -/

namespace R_90

theorem eq_zero_of_toPoly_of_toDual {z : R_90} (h1 : toPoly_90 z = 0) (h2 : toDual_90 z = 0) :
    z = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp (mem_span_x_90_iff.mpr h1)
  rw [mul_x_90] at h2 ⊢
  rw [map_mul, toDual_90_C, toDual_90_x, TrivSqZeroExt.inl_mul_inr] at h2
  have hc : ev0_90 s = 0 := by simpa using congrArg TrivSqZeroExt.snd h2
  rw [hc, C_mul_x_90_eq_zero_iff]

theorem P_155_poly : P_155 (Polynomial ℚ) := by
  intro f g hfg i j
  rcases mul_eq_zero.mp hfg with rfl | rfl <;> simp

end R_90

open R_90 in
/-- **`RING_000090` is Armendariz** (`PROP_000155`). -/
@[dart_ring_property]
theorem P_155_R_90 : P_155 R_90 := by
  intro f g hfg i j
  refine eq_zero_of_toPoly_of_toDual ?_ ?_
  · have h := P_155_poly (f.map toPoly_90) (g.map toPoly_90)
      (by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]) i j
    rw [coeff_map, coeff_map] at h
    rw [map_mul]; exact h
  · have h := R_62.P_155_dual (f.map toDual_90) (g.map toDual_90)
      (by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]) i j
    rw [coeff_map, coeff_map] at h
    rw [map_mul]; exact h

end DartLean
