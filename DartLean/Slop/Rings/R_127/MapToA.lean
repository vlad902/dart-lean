module

public import DartLean.Slop.Rings.R_127.Embedding

@[expose] public section

namespace DartLean

universe u

/-! # The map `R_127 → K⟦x⟧⟦y⟧`

`R = S[W]/(W² − z)` is Nagata's normal local ring (Nagata, *Local Rings*, Interscience 1962,
Appendix, Example 7).  We map `R` to `A = K⟦x⟧⟦y⟧` by `φ : W ↦ y + w` over the inclusion
`toA : S ↪ A`; this is well defined since `toA z = (y + w)²`.  The elements `xA`, `yA` are the
images of `xR`, `yR`, and `xA` is prime (`R_127.N.xA_prime`) while `xA ∤ yA` (`not_xA_dvd_yA`). -/

namespace R_127

open Polynomial

variable (prm : R_127.Param.{u})

/-- `φ : R = S[W]/(W² − z) → K⟦x⟧⟦y⟧`, `W ↦ y + w`. -/
noncomputable def toAR : R_127 prm →+* R_127.Core.A (R_127k prm) :=
  Ideal.Quotient.lift (Ideal.span {f_127 prm})
    (eval₂RingHom (R_127.N.toA prm) (R_127.Core.yA _ + R_127.Core.wA prm.w)) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul]
      refine mul_eq_zero_of_right _ ?_
      simp [f_127, R_127.N.toA_zS, R_127.Core.zA]

/-- `x ∈ R`. -/
noncomputable def xR : R_127 prm := Ideal.Quotient.mk _ (C (R_127.N.xS prm))

/-- `y ∈ R`. -/
noncomputable def yR : R_127 prm := Ideal.Quotient.mk _ (C (R_127.N.yS prm))

theorem toAR_xR : toAR prm (xR prm) = R_127.Core.xA (R_127k prm) := by
  rw [toAR, xR, Ideal.Quotient.lift_mk, coe_eval₂RingHom, eval₂_C, R_127.N.toA_xS]

theorem toAR_yR : toAR prm (yR prm) = R_127.Core.yA (R_127k prm) := by
  rw [toAR, yR, Ideal.Quotient.lift_mk, coe_eval₂RingHom, eval₂_C, R_127.N.toA_yS]

theorem not_xA_dvd_yA : ¬ R_127.Core.xA (R_127k prm) ∣ R_127.Core.yA (R_127k prm) := by
  rw [R_127.N.xA_dvd_iff]
  simp [R_127.Core.yA, PowerSeries.X_ne_zero]

end R_127

end DartLean
