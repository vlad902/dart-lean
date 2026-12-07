module

public import DartLean.Slop.Rings.R_196.Specialize
public import DartLean.Slop.RingProperties.P_95.Def

/-! # `R_196` and `P_95`

`exists_eq_mul_of_P_95`: any ring, left p-injective and `r a = 0 → r b = 0` ⟹ `b ∈ aR`.
-/

@[expose] public section

namespace DartLean

universe u

open R_196 TrivSqZeroExt FreeField R196

/-- In a left principally injective ring, if every `r` with `r a = 0` has `r b = 0`, then
`b ∈ aR`: the map `r a ↦ r b` on `Ra` extends to right multiplication by some `c`. -/
theorem exists_eq_mul_of_P_95 {S : Type u} [Ring S] (h : P_95.toPred S) (a b : S)
    (hab : ∀ r : S, r * a = 0 → r * b = 0) : ∃ c, b = a * c := by
  have hrange : LinearMap.range (LinearMap.mulRight S a) = Ideal.span {a} := by
    ext z
    simp only [LinearMap.mem_range, LinearMap.mulRight_apply, Ideal.mem_span_singleton']
  have hle : LinearMap.ker (LinearMap.mulRight S a) ≤ LinearMap.ker (LinearMap.mulRight S b) :=
    fun r hr => hab r hr
  let f : (Ideal.span {a} : Ideal S) →ₗ[S] S :=
    (LinearMap.ker (LinearMap.mulRight S a)).liftQ (LinearMap.mulRight S b) hle ∘ₗ
      (LinearMap.mulRight S a).quotKerEquivRange.symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _ hrange.symm).toLinearMap
  obtain ⟨g, hg⟩ := h a f
  have h1 : g a = b := by
    rw [hg a (Ideal.subset_span rfl)]
    have e : (LinearEquiv.ofEq _ _ hrange.symm) ⟨a, Ideal.subset_span rfl⟩ =
        ⟨LinearMap.mulRight S a 1, LinearMap.mem_range_self _ _⟩ :=
      Subtype.ext (by simp)
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [e, LinearMap.quotKerEquivRange_symm_apply_image]
    simp
  refine ⟨g 1, ?_⟩
  have := g.map_smul a 1
  rw [smul_eq_mul, smul_eq_mul, mul_one] at this
  rw [← h1, this]

/-- `PROP_000095` fails on the left for `RING_000196`. With `a = (0, [x11⁻¹])` and
`b = (0, [x11⁻¹ y11])`, `r a = 0 → r b = 0`, so p-injectivity gives `b = a c`. That means
`y11 - f' ∈ x11 W` for `f' = c.fst`, and `ψ2` turns it into `-T⁻¹ ∈ ℚ[T]`. -/
@[dart_ring_property]
theorem not_P_95_left_R_196 (prm : R_196.Param.{u}) : ¬ P_95.left (R_196 prm) := by
  intro h
  have h' : P_95.toPred (T prm) := h
  have hφ : φ prm (gen 0) ≠ 0 := (map_ne_zero_iff _ φ_injective).mpr (gen_ne_zero 0)
  set u := (φ prm (gen 0))⁻¹ with hu
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_95 h' (inr (mk u))
    (inr (mk (u * prm.j (Ymat 0 0)))) (fun r hr => by
      rw [mul_inr_eq, smul_mk] at hr ⊢
      obtain ⟨w, hw⟩ := mk_eq_zero.mp (inr_injective (hr.trans (inr_zero A8).symm))
      rw [← mul_assoc, ← hw, ← map_mul, mk_eq_zero.mpr ⟨_, rfl⟩, inr_zero])
  rw [inr_mul_eq, op_smul_mk] at hc
  have hz : mk (u * prm.j (Ymat 0 0) - u * φ prm c.fst) = 0 := by
    rw [mk_sub', inr_injective hc, sub_self]
  obtain ⟨w, hw⟩ := mk_eq_zero.mp hz
  have key : prm.j (toW (gen 0) * w) = prm.j (Ymat 0 0 - toW c.fst) := by
    rw [map_mul, hw, ← φ_apply, mul_sub, ← mul_assoc, ← mul_assoc, hu, mul_inv_cancel₀ hφ,
      one_mul, one_mul, map_sub, φ_apply]
  have h2 := congrArg ψ2 (prm.injective key)
  rw [map_mul, ψ2_x11, zero_mul, map_sub, ψ2_y11, ψ2_toW] at h2
  refine toLaurent_ne_C_mul_T_neg_one (p2 c.fst) (c := -1) (by norm_num) ?_
  have e : (LaurentPolynomial.C (-1 : ℚ) * LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) =
      -LaurentPolynomial.T (-1) := by simp
  rw [e]
  linear_combination h2

/-- `PROP_000095` fails on the right for `RING_000196`, via the opposite member. -/
@[dart_ring_property]
theorem not_P_95_right_R_196 (prm : R_196.Param.{u}) : ¬ P_95.right (R_196 prm) := fun h =>
  not_P_95_left_R_196 prm.op ((right_iff_left_op prm P_95).mp h)

end DartLean
