module

public import DartLean.Slop.Rings.R_196.Specialize
public import DartLean.Slop.RingProperties.P_157.Def

@[expose] public section

namespace DartLean

universe u

open R_196 TrivSqZeroExt FreeField R196

/-- `PROP_000157` fails on the left for `RING_000196`. Put `q = φ(1 - x'11 x11)`, `n = [q⁻¹]`
and `m = x11 • n`. Since `x'11 • m = [q⁻¹ - 1] = n`, `(0, m)` and `(0, n)` generate the same
principal left ideal. A unit `v` has scalar `v.fst = c`, and `(0, m) = v (0, n)` would give
`w (1 - x'11 x11) = x11 - c` in `W`; `ψ3 (±1)` turns it into `0 = ±1 - c`. -/
@[dart_ring_property]
theorem not_P_157_left_R_196 (prm : R_196.Param.{u}) : ¬ P_157.left (R_196 prm) := by
  intro h
  have h' : P_157.toPred (T prm) := h
  have hq0 : (1 - gen 4 * gen 0 : A8) ≠ 0 := fun h0 => by
    have := congrArg eps0 h0
    simp [eps0, gen] at this
  set q := φ prm (1 - gen 4 * gen 0) with hq
  have hq' : q ≠ 0 := (map_ne_zero_iff _ φ_injective).mpr hq0
  set n : M prm := mk q⁻¹ with hn
  set m : M prm := gen 0 • n with hm
  have h4 : gen 4 • m = n := by
    have e : φ prm (gen 4 * gen 0) = 1 - q := by rw [hq, map_sub, map_one, sub_sub_cancel]
    rw [hm, hn, smul_mk, smul_mk, ← mul_assoc, ← map_mul, e, sub_mul, one_mul,
      mul_inv_cancel₀ hq', mk_sub', mk_eq_zero.mpr ⟨1, map_one _⟩, sub_zero]
  have hset : {x : T prm | ∃ r : T prm, x = r * inr m} = {x : T prm | ∃ r : T prm, x = r * inr n} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨inl (r.fst * gen 0), by rw [mul_inr_eq, mul_inr_eq, fst_inl, mul_smul]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨inl (r.fst * gen 4), by rw [mul_inr_eq, mul_inr_eq, fst_inl, mul_smul, h4]⟩
  obtain ⟨v, hv, hvm⟩ := h' (inr m) (inr n) hset
  rw [mul_inr_eq] at hvm
  obtain ⟨c, hc⟩ := eq_algebraMap_of_isUnit (isUnit_iff_isUnit_fst.mp hv)
  rw [hc, hm, hn, smul_mk, smul_mk] at hvm
  have hz : mk (φ prm (gen 0 - algebraMap ℚ A8 c) * q⁻¹) = 0 := by
    rw [map_sub, sub_mul, mk_sub', inr_injective hvm, sub_self]
  obtain ⟨w, hw⟩ := mk_eq_zero.mp hz
  have key : prm.j (w * toW (1 - gen 4 * gen 0)) = prm.j (toW (gen 0 - algebraMap ℚ A8 c)) := by
    rw [map_mul, hw, ← φ_apply, ← φ_apply, ← hq, inv_mul_cancel_right₀ hq']
  have hW := prm.injective key
  have e : ∀ t : ℚ, ψ3 t w * (1 - t * t) = t - c := fun t => by
    have := congrArg (ψ3 t) hW
    simpa [ψ3_toW, h3, g3, gen] using this
  have e1 := e 1
  have e2 := e (-1)
  norm_num at e1 e2
  linarith

/-- `PROP_000157` fails on the right for `RING_000196`, via the opposite member. -/
@[dart_ring_property]
theorem not_P_157_right_R_196 (prm : R_196.Param.{u}) : ¬ P_157.right (R_196 prm) := fun h =>
  not_P_157_left_R_196 prm.op ((right_iff_left_op prm P_157).mp h)

end DartLean
