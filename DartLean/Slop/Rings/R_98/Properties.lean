module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Rings.R_98.Def
public import DartLean.Slop.Excellence.FieldExcellentP136
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_98.Dimension
public import DartLean.Slop.RingProperties.P_166.Meta
public import DartLean.Slop.RingProperties.P_27.Meta
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_7.Properties

@[expose] public section

/-! # `R_98`: ring-property facts

Proofs of `P_m` facts about `R_98` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000098` does **not** have stable range 1 (`PROP_000027`): `ℚ[X]` is an image of
`ℚ[x_1, …, x_n]` (kill all variables but the first), stable range 1 passes to quotients
(`MP_4_P_27`), and `ℚ[X]` lacks it (`not_P_27_R_7`). -/
@[dart_ring_property]
theorem not_P_27_R_98 (prm : R_98.Param) : ¬ P_27 (R_98 prm) := fun h => by
  have i0 : Fin prm.n := ⟨0, by have := prm.one_lt_n; omega⟩
  let g : MvPolynomial (Fin prm.n) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun i => if i = i0 then Polynomial.X else 0)
  have himg : ImageOf R_7 (R_98 prm) :=
    ⟨(g : MvPolynomial (Fin prm.n) ℚ →+* Polynomial ℚ), fun p =>
      ⟨Polynomial.aeval (MvPolynomial.X i0) p, by
        change g _ = _
        rw [← Polynomial.aeval_algHom_apply]
        simp [g]⟩⟩
  exact not_P_27_R_7 (himg.left_of_MP_4 MP_4_P_27 h)

end

section

/-- `ℚ[x_1, …, x_n]` is a Jacobson ring (`PROP_000125`): a finitely generated algebra over a
field (Hilbert's Nullstellensatz; Mathlib's `MvPolynomial.isJacobsonRing`). -/
@[dart_ring_property]
theorem P_125_R_98 (prm : R_98.Param) : P_125 (R_98 prm) := by
  dsimp [P_125, R_98]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  infer_instance

end

section

/-- `ℚ[x₁, …, xₙ]` is excellent: a finitely generated algebra over a field
(`P_136_of_finiteType_field`). -/
@[dart_ring_property]
theorem P_136_R_98 (prm : R_98.Param) : P_136 (R_98 prm) :=
  P_136_of_finiteType_field (K := ℚ) (MvPolynomial (Fin prm.n) ℚ) inferInstance

end

section

/-- **`RING_000098` is countable (`PROP_000149`).** -/
@[dart_ring_property]
theorem P_149_R_98 (prm : R_98.Param) : P_149 (R_98 prm) := by
  dsimp [P_149]
  rw [← Cardinal.mk_le_aleph0_iff, R_98_card_eq]

end

section

open MvPolynomial

/-! ### `RING_000098` (`ℚ[x_1, …, x_n]`, `n > 1`) is **not** an `h`-local domain (`PROP_000166`)

DART's reason: the prime `(x_2, …, x_n)` lies in the two maximal ideals `(x_1, x_2, …, x_n)` and
`(x_1 − 1, x_2, …, x_n)`.  This needs `n ≥ 2` (for `n = 1`, `ℚ[x]` is a PID, hence `h`-local);
`R_98.Param` carries DaRT's `1 < n`.

Formalized via `not_isHLocal_of_surjective` applied to the surjection
`π : ℚ[x₀, …, x_{n-1}] ↠ ℚ[X]`, `x₀ ↦ X`, `xᵢ ↦ 0` (`i > 0`): its kernel contains `x₁ ≠ 0`,
and `ℚ[X]` has the distinct maximal ideals `ker(eval 0)`, `ker(eval 1)`. -/

namespace R_98

variable (n : ℕ)

/-- `π : ℚ[x₀, …, x_{n-1}] → ℚ[X]`, `x₀ ↦ X` and `xᵢ ↦ 0` for `i > 0`. -/
noncomputable def proj : MvPolynomial (Fin n) ℚ →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun i => if i.val = 0 then Polynomial.X else 0

@[simp] theorem proj_C (r : ℚ) : proj n (C r) = Polynomial.C r := by simp [proj]

@[simp] theorem proj_X (i : Fin n) :
    proj n (X i) = if i.val = 0 then Polynomial.X else 0 := by simp [proj]

theorem proj_surjective (hn : 0 < n) : Function.Surjective (proj n) := by
  intro p
  refine ⟨Polynomial.eval₂ C (X ⟨0, hn⟩) p, ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial k a => simp [Polynomial.eval₂_monomial, Polynomial.C_mul_X_pow_eq_monomial]

theorem X_one_mem_ker (hn : 1 < n) : (X ⟨1, hn⟩ : MvPolynomial (Fin n) ℚ) ∈ RingHom.ker (proj n) := by
  simp [RingHom.mem_ker]

theorem ker_ne_bot (hn : 1 < n) : RingHom.ker (proj n) ≠ ⊥ := by
  intro h
  have hmem := X_one_mem_ker n hn
  rw [h, Ideal.mem_bot] at hmem
  exact X_ne_zero _ hmem

theorem ker_eval_isMaximal (a : ℚ) : (RingHom.ker (Polynomial.evalRingHom a)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r => ⟨Polynomial.C r, by simp⟩

theorem ker_evalZero_ne_ker_evalOne :
    RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) ≠ RingHom.ker (Polynomial.evalRingHom (1 : ℚ)) := by
  intro h
  have hX : (Polynomial.X : Polynomial ℚ) ∈ RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) := by
    simp [RingHom.mem_ker]
  rw [h, RingHom.mem_ker] at hX
  simp at hX

theorem not_isHLocal (hn : 1 < n) : ¬ IsHLocal (MvPolynomial (Fin n) ℚ) :=
  not_isHLocal_of_surjective (proj n) (proj_surjective n (by omega)) (ker_ne_bot n hn)
    (ker_eval_isMaximal 0) (ker_eval_isMaximal 1) ker_evalZero_ne_ker_evalOne

end R_98

/-- DART records `PROP_000166` (`h`-local domain) as **false** for `RING_000098`. -/
@[dart_ring_property]
theorem not_P_166_R_98 (prm : R_98.Param) : ¬ P_166 (R_98 prm) := by
  rintro ⟨hcomm, hdom, hhl⟩
  exact R_98.not_isHLocal prm.n prm.one_lt_n hhl

end

end DartLean
