module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_186.Def
public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Excellence.FieldExcellentP136
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_27.Meta
public import DartLean.Slop.Rings.R_7.Properties
public import DartLean.Slop.RingProperties.P_6.Def

@[expose] public section

/-! # `R_186`: ring-property facts

Proofs of `P_m` facts about `R_186` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `R_186` is **not** semiprimitive: the image of `f = a² - a + bc` is a nonzero element of the
Jacobson radical.  Indeed `1 + I` was inverted, so for every `y = n/d ∈ R_186` the element
`f·y + 1 = (f·n + d)/d` has numerator in `1 + I` and is therefore a unit
(`isUnit_mul_add_one`); `Ring.mem_jacobson_iff` turns that into membership in `J(R_186)`.
And `f ≠ 0` in `R_186` because `1 + I` consists of nonzerodivisors of the domain `ℚ[a, b, c]`. -/
@[dart_ring_property]
theorem not_P_6_R_186 : ¬ P_6 R_186 := by
  dsimp [P_6]
  intro h
  have hmem : f_186 ∈ Ring.jacobson R_186 :=
    Ring.mem_jacobson_iff.mpr fun y =>
      isUnit_mul_add_one R_186.Core.f (Ideal.mem_span_singleton_self R_186.Core.f) y
  rw [h, Ideal.mem_bot] at hmem
  exact f_186_ne_zero hmem

end

section

namespace R_186.Core

/-- `ℚ[a, b, c] → ℚ[X]`, `a, b ↦ 0`, `c ↦ X`. -/
noncomputable def toPoly : Base →+* Polynomial ℚ :=
  (MvPolynomial.aeval (R := ℚ) (S₁ := Polynomial ℚ) ![0, 0, Polynomial.X]).toRingHom

theorem toPoly_f : toPoly f = 0 := by
  simp [toPoly, f]

theorem toPoly_surjective : Function.Surjective toPoly := by
  intro p
  refine ⟨Polynomial.aeval (MvPolynomial.X 2 : Base) p, ?_⟩
  have h : ∀ q : Polynomial ℚ, toPoly (Polynomial.aeval (MvPolynomial.X 2 : Base) q) = q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n r =>
        simp [toPoly, ← Polynomial.C_mul_X_pow_eq_monomial]
  exact h p

theorem toPoly_isUnit (s : S) : IsUnit (toPoly (s : Base)) := by
  have hs : toPoly ((s : Base) - 1) = 0 := by
    have hmem : (s : Base) - 1 ∈ I := s.property
    rw [I, Ideal.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    rw [ht, map_mul, toPoly_f, zero_mul]
  rw [map_sub, map_one, sub_eq_zero] at hs
  rw [hs]; exact isUnit_one

end R_186.Core

/-- The surjection `R_186 ↠ ℚ[X]`. -/
noncomputable def R_186.toPoly : R_186 →+* R_7 :=
  IsLocalization.lift (M := R_186.Core.S) (S := R_186) (g := R_186.Core.toPoly) R_186.Core.toPoly_isUnit

theorem R_186.toPoly_surjective : Function.Surjective R_186.toPoly := by
  intro p
  obtain ⟨x, hx⟩ := R_186.Core.toPoly_surjective p
  exact ⟨algebraMap R_186.Core.Base R_186 x, by
    rw [R_186.toPoly, IsLocalization.lift_eq]; exact hx⟩

/-- `RING_000186` does not have stable range 1 (`PROP_000027`): it surjects onto `ℚ[X]`
(`a, b ↦ 0`, `c ↦ X`; the localization at `1 + I` is inverted because `I ↦ 0`), and stable range
1 passes to quotients (`MP_4_P_27`). -/
@[dart_ring_property]
theorem not_P_27_R_186 : ¬ P_27 R_186 := fun h =>
  not_P_27_R_7 (ImageOf.left_of_MP_4 MP_4_P_27 ⟨R_186.toPoly, R_186.toPoly_surjective⟩ h)

end

section

/-- `R_186` is a UFD: `ℚ[a, b, c]` is one (Gauss), `1 + I` consists of nonzerodivisors so the
localization is a domain, and a localization of a UFD is a UFD
(`UniqueFactorizationMonoid.of_isLocalization`). -/
@[dart_ring_property]
theorem P_114_R_186 : P_114 R_186 := by
  dsimp [P_114]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_, ?_⟩ <;> infer_instance

end

section

/-! ### `RING_000186 = (1 + I)⁻¹ℚ[a, b, c]` is regular (`PROP_000116`, **has**)

`ℚ[a, b, c]` is regular and a localization of a regular ring is regular
(`TauCeti.IsRegularRing.of_isLocalization`). -/

/-- `R_186` is a regular ring. -/
theorem R_186_isRegularRing : IsRegularRing R_186 :=
  have : IsRegularRing R_186.Core.Base := inferInstanceAs (IsRegularRing (MvPolynomial (Fin 3) ℚ))
  TauCeti.IsRegularRing.of_isLocalization R_186.Core.S R_186

/-- `RING_000186` is regular. -/
@[dart_ring_property]
theorem P_116_R_186 : P_116 R_186 := by
  dsimp [P_116]
  exact ⟨⟨⟨mul_comm⟩⟩, R_186_isRegularRing⟩

end

section

/-- `(1 + I)⁻¹ℚ[a, b, c]` is excellent: it is a localization of the finitely generated
`ℚ`-algebra `ℚ[a, b, c]` (`P_136_of_isLocalization_of_finiteType_field`). -/
@[dart_ring_property]
theorem P_136_R_186 : P_136 R_186 :=
  P_136_of_isLocalization_of_finiteType_field (K := ℚ) R_186.Core.Base inferInstance R_186.Core.S
    (Localization R_186.Core.S)

end

section

/-- `R_186` is countable: it is a quotient of `ℚ[a, b, c] × (1 + I)`, and `ℚ[a, b, c]` is
countable. -/
@[dart_ring_property]
theorem P_149_R_186 : P_149 R_186 := by
  dsimp [P_149]
  infer_instance

end

end DartLean
