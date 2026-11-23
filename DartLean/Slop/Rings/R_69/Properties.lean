module

public import DartLean.Slop.Rings.R_69.Def
public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.Excellence.LocalizationExcellent
public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_76.Def

@[expose] public section

/-! # `R_69`: ring-property facts

Proofs of `P_m` facts about `R_69` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000065` (domain + PID) on the left for `RING_000069`.** -/
@[dart_ring_property]
theorem P_65_left_R_69 : P_65.left R_69 := ⟨inferInstance, inferInstance⟩

end

section

/-- `ℤ_{(2)}` is excellent: DART's reason is "localization of an excellent ring is excellent".
`ℤ` is excellent (Stacks 07QS) and each conjunct passes to localizations. -/
@[dart_ring_property]
theorem P_136_R_69 : P_136 R_69 :=
  P_136_of_isLocalization ℤ isGrothendieckRing_int isJ2_int m_69.primeCompl R_69

end

section

/-! ### `RING_000069 = ℤ_(2)` is not Henselian (`PROP_000150`, **lacks**)

`f = T² + T + 2` is monic, `f(0) = 2 ∈ 𝔪` and `f'(0) = 1` is a unit, so a Henselian ring would
have a root of `f`.  But `ℤ_(2) ⊆ ℚ` (via `IsLocalization.lift`) and `f` has no rational root
(`q² + q + 2 > 0`, discriminant `-7`). -/

namespace R_69

/-- The inclusion `ℤ_(2) →+* ℚ`. -/
noncomputable def toRat : R_69 →+* ℚ :=
  IsLocalization.lift (M := m_69.primeCompl) (S := R_69) (g := Int.castRingHom ℚ) (by
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := fun h => hy (h ▸ m_69.zero_mem)
    exact (isUnit_iff_ne_zero.mpr (by simpa using hy0)))

end R_69

@[dart_ring_property]
theorem not_P_150_R_69 : ¬ P_150 R_69 := by
  rintro ⟨_, hhen⟩
  have hH : HenselianLocalRing R_69 := hhen
  have hm : algebraMap ℤ R_69 2 ∈ IsLocalRing.maximalIdeal R_69 :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R_69 m_69 (2 : ℤ)).2
      (Ideal.mem_span_singleton_self _)
  open Polynomial in
  obtain ⟨a, ha, -⟩ := hH.is_henselian (X ^ 2 + X + C 2 : R_69[X]) (by monicity!) 0
    (by simpa using hm) (by simp)
  open Polynomial in
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at ha
  have h2 : (R_69.toRat a) ^ 2 + R_69.toRat a + 2 = 0 := by
    have := congrArg R_69.toRat ha
    simpa only [map_add, map_pow, map_zero, map_ofNat] using this
  nlinarith [sq_nonneg (R_69.toRat a + 1 / 2)]

end

end DartLean
