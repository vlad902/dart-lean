module

public import DartLean.Slop.Rings.R_196.Specialize
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

namespace DartLean

universe u

open R_196 TrivSqZeroExt FreeField R196

/-- `PROP_000073` fails on the left for `RING_000196`: `y = (0, [x11⁻¹]) ≠ 0` has an essential
left annihilator. It contains `0 ⋉ M`, and any `z` with `z.fst = f ≠ 0` has the nonzero multiple
`(0, [x11⁻¹ (φ f)⁻¹]) · z = (0, [x11⁻¹]) ∈ 0 ⋉ M`. -/
@[dart_ring_property]
theorem not_P_73_left_R_196 (prm : R_196.Param.{u}) : ¬ P_73.left (R_196 prm) := by
  intro h
  have h' : IsLeftNonsingular (T prm) := h
  set y : T prm := inr (mk (φ prm (gen 0))⁻¹) with hy
  have hess : IsEssential (leftAnnihilator ({y} : Set (T prm))) := by
    intro K hK hbot
    obtain ⟨z, hzK, hz⟩ := (Submodule.ne_bot_iff K).mp hK
    have hmem : ∀ c ∈ K, c.fst = 0 → c = 0 := fun c hcK hc0 => by
      have : c ∈ leftAnnihilator ({y} : Set (T prm)) ⊓ K :=
        ⟨mem_leftAnnihilator_singleton.mpr (mul_eq_zero_of_fst hc0 rfl), hcK⟩
      rw [hbot] at this
      exact this
    by_cases h0 : z.fst = 0
    · exact hz (hmem z hzK h0)
    · have hf : φ prm z.fst ≠ 0 := (map_ne_zero_iff _ φ_injective).mpr h0
      set c : T prm := inr (mk ((φ prm (gen 0))⁻¹ * (φ prm z.fst)⁻¹)) with hc
      have hcz : c * z ∈ K := K.smul_mem c hzK
      have h1 := hmem (c * z) hcz (by simp [hc])
      rw [hc, inr_mul_eq, op_smul_mk, inv_mul_cancel_right₀ hf] at h1
      exact mk_inv_gen_ne_zero (prm := prm) 0 (inr_injective (h1.trans (inr_zero A8).symm))
  have := congrArg snd (h' y hess)
  exact mk_inv_gen_ne_zero (prm := prm) 0 (by simpa [hy] using this)

/-- `PROP_000073` fails on the right for `RING_000196`, via the opposite member. -/
@[dart_ring_property]
theorem not_P_73_right_R_196 (prm : R_196.Param.{u}) : ¬ P_73.right (R_196 prm) := fun h =>
  not_P_73_left_R_196 prm.op ((right_iff_left_op prm P_73).mp h)

end DartLean
