module

public import DartLean.Slop.Rings.R_127.Embedding
public import Mathlib.Algebra.Polynomial.Bivariate

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000127`: `x, y, z` are algebraically independent; `S[1/x]` comes from `K[x, y, z]`

* `phiW_injective`: `x, w` are algebraically independent over `K` (`w` transcendental over `K(x)`);
* `evalA_injective`: `x, y, z = (y + w)²` are algebraically independent in `K⟦x⟧⟦y⟧` — `w` is
  transcendental over `K[x, y]` (expand in `y` and use `phiW_injective` coefficientwise), hence so
  are `y + w` and `(y + w)²`;
* `evalXYZ_injective`: the same in `S`;
* `exists_pow_mul_mul_eq_evalXYZ`: every `s ∈ S` has `xⁿ s u ∈ K[x, y, z]` for a unit `u`
  (`xⁱ z_{i+1} = z − (y + ∑_{j≤i} aⱼxʲ)²`);
* `zS_sub_sq_mem_span`: `z ≡ (y + ∑_{i≤N} aᵢxⁱ)² mod xᴺ S`. -/

namespace R_127.N

open Polynomial

variable (prm : R_127.Param.{u})

/-- `K[X][Θ] → K⟦x⟧`, `X ↦ x`, `Θ ↦ w`. -/
noncomputable def phiW : Polynomial (Polynomial (R_127k prm)) →+* PowerSeries (R_127k prm) :=
  eval₂RingHom Polynomial.coeToPowerSeries.ringHom prm.w

open scoped RatFunc in
/-- **`x` and `w` are algebraically independent over `K`.** -/
theorem phiW_injective : Function.Injective (phiW prm) := by
  have hz := transcendental_iff_injective.mp prm.transcendental
  rw [injective_iff_map_eq_zero]
  intro P hP
  have key : Polynomial.aeval (HahnSeries.ofPowerSeries ℤ (R_127k prm) prm.w)
      (P.map (algebraMap (Polynomial (R_127k prm)) (RatFunc (R_127k prm))))
      = HahnSeries.ofPowerSeries ℤ (R_127k prm) (phiW prm P) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, phiW, Polynomial.coe_eval₂RingHom,
      Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    rfl
  have h0 : P.map (algebraMap (Polynomial (R_127k prm)) (RatFunc (R_127k prm)))
      = (0 : Polynomial (Polynomial (R_127k prm))).map
        (algebraMap (Polynomial (R_127k prm)) (RatFunc (R_127k prm))) := by
    rw [Polynomial.map_zero]
    apply hz
    rw [key, hP, map_zero, map_zero]
  exact Polynomial.map_injective (algebraMap (Polynomial (R_127k prm)) (RatFunc (R_127k prm)))
    (IsFractionRing.injective _ _) h0

/-- `K[X][Y] → K⟦x⟧⟦y⟧`, `X ↦ x`, `Y ↦ y`. -/
noncomputable def evalA₂ : Polynomial (Polynomial (R_127k prm)) →+* R_127.Core.A (R_127k prm) :=
  eval₂RingHom (eval₂RingHom (algebraMap (R_127k prm) (R_127.Core.A (R_127k prm)))
    (R_127.Core.xA (R_127k prm))) (R_127.Core.yA (R_127k prm))

/-- `K[X][Y][Z] → K⟦x⟧⟦y⟧`, `X ↦ x`, `Y ↦ y`, `Z ↦ z = (y + w)²`. -/
noncomputable def evalA : Polynomial (Polynomial (Polynomial (R_127k prm))) →+*
    R_127.Core.A (R_127k prm) :=
  eval₂RingHom (evalA₂ prm) (R_127.Core.zA prm.w)

theorem toA_comp_evalXYZ : (toA prm).comp (evalXYZ prm) = evalA prm := by
  ext c <;> simp [evalXYZ, evalA, evalA₂, toA_kS, toA_xS, toA_yS, toA_zS]

/-- **`w` is transcendental over `K[x, y]`**, as an injectivity statement. -/
theorem eval₂_evalA₂_wA_injective :
    Function.Injective (eval₂RingHom (evalA₂ prm) (R_127.Core.wA prm.w)) := by
  have heq : eval₂RingHom (evalA₂ prm) (R_127.Core.wA prm.w)
      = (Polynomial.coeToPowerSeries.ringHom (R := PowerSeries (R_127k prm))).comp
        ((mapRingHom (phiW prm)).comp
          (Bivariate.swap (R := Polynomial (R_127k prm))).toRingHom) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' (Polynomial.ringHom_ext
      (fun c => ?_) ?_) ?_) ?_
    · simp [phiW, evalA₂, R_127.Core.algebraMap_A, Bivariate.swap_C_C]
    · simp [phiW, evalA₂, R_127.Core.xA, Bivariate.swap_C_C]
    · simp [phiW, evalA₂, R_127.Core.yA, Bivariate.swap_X]
    · simp [phiW, R_127.Core.wA, Bivariate.swap_Y]
  have hinj : Function.Injective (fun p : Polynomial (PowerSeries (R_127k prm)) =>
      (p : PowerSeries (PowerSeries (R_127k prm)))) :=
    Polynomial.coe_injective (PowerSeries (R_127k prm))
  rw [heq, RingHom.coe_comp, RingHom.coe_comp]
  exact Function.Injective.comp hinj
    ((Polynomial.map_injective _ (phiW_injective prm)).comp (AlgEquiv.injective _))

/-- **`x, y, z` are algebraically independent** in `K⟦x⟧⟦y⟧`. -/
theorem evalA_injective : Function.Injective (evalA prm) := by
  let _ : Algebra (Polynomial (Polynomial (R_127k prm))) (R_127.Core.A (R_127k prm)) :=
    (evalA₂ prm).toAlgebra
  have hw : Transcendental (Polynomial (Polynomial (R_127k prm))) (R_127.Core.wA prm.w) :=
    transcendental_iff_injective.mpr (eval₂_evalA₂_wA_injective prm)
  have hyw : Transcendental (Polynomial (Polynomial (R_127k prm)))
      (R_127.Core.yA (R_127k prm) + R_127.Core.wA prm.w) := by
    intro h
    apply hw
    have hy : IsAlgebraic (Polynomial (Polynomial (R_127k prm))) (R_127.Core.yA (R_127k prm)) := by
      have := isAlgebraic_algebraMap (R := Polynomial (Polynomial (R_127k prm)))
        (A := R_127.Core.A (R_127k prm)) (X : Polynomial (Polynomial (R_127k prm)))
      rwa [RingHom.algebraMap_toAlgebra, evalA₂, coe_eval₂RingHom, eval₂_X] at this
    simpa using h.sub hy
  have hz := hyw.pow two_pos
  exact transcendental_iff_injective.mp hz

theorem evalXYZ_injective : Function.Injective (evalXYZ prm) := by
  have h := evalA_injective prm
  rw [← toA_comp_evalXYZ, RingHom.coe_comp] at h
  exact h.of_comp

theorem evalA_C_C_X : evalA prm (C (C X)) = R_127.Core.xA (R_127k prm) := by simp [evalA, evalA₂]

theorem evalA_C_C (p : Polynomial (R_127k prm)) :
    evalA prm (C (C p)) = p.eval₂ (algebraMap (R_127k prm) (R_127.Core.A (R_127k prm)))
      (R_127.Core.xA (R_127k prm)) := by simp [evalA, evalA₂]

/-- `T[1/x] = K[x, y, z][1/x]`, inside `K⟦x⟧⟦y⟧`. -/
theorem exists_xA_pow_mul_eq_evalA :
    ∀ a ∈ R_127.Core.sub prm.w, ∃ n : ℕ, ∃ φ : Polynomial (Polynomial (Polynomial (R_127k prm))),
      R_127.Core.xA (R_127k prm) ^ n * a = evalA prm φ := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨0, C (C X), by simp [evalA, evalA₂]⟩
    · exact ⟨0, C X, by simp [evalA, evalA₂]⟩
    · cases i with
      | zero => exact ⟨0, X, by simp [evalA, R_127.Core.zs]⟩
      | succ i =>
        refine ⟨i + 1, X - (C X + C (C (PowerSeries.trunc (i + 2) prm.w))) ^ 2, ?_⟩
        rw [R_127.Core.xA_pow_mul_zs, trunc_eq_eval₂]
        simp [evalA, evalA₂, eval₂_pow, eval₂_add]
  | algebraMap c => exact ⟨0, C (C (C c)), by simp [evalA, evalA₂]⟩
  | add a b _ _ iha ihb =>
    obtain ⟨n, φ, hφ⟩ := iha
    obtain ⟨m, ψ, hψ⟩ := ihb
    refine ⟨n + m, C (C X) ^ m * φ + C (C X) ^ n * ψ, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, evalA_C_C_X, ← hφ, ← hψ]
    ring
  | mul a b _ _ iha ihb =>
    obtain ⟨n, φ, hφ⟩ := iha
    obtain ⟨m, ψ, hψ⟩ := ihb
    refine ⟨n + m, φ * ψ, ?_⟩
    rw [map_mul, ← hφ, ← hψ]
    ring

/-- **`S[1/x]` is a localization of `K[x, y, z]`**, in the form: for every `s ∈ S` there are
`n`, `φ ∈ K[X][Y][Z]` and a unit `u` with `xⁿ·s·u = φ(x, y, z)`. -/
theorem exists_pow_mul_mul_eq_evalXYZ (s : S_127 prm) :
    ∃ n : ℕ, ∃ φ : Polynomial (Polynomial (Polynomial (R_127k prm))), ∃ u : S_127 prm,
      IsUnit u ∧ xS prm ^ n * s * u = evalXYZ prm φ := by
  obtain ⟨t, u, hu, hsu⟩ := exists_mul_eq_algebraMap prm s
  obtain ⟨n, φ, hφ⟩ := exists_xA_pow_mul_eq_evalA prm t.val t.property
  refine ⟨n, φ, u, hu, toA_injective prm ?_⟩
  rw [mul_assoc, hsu, map_mul, map_pow, toA_xS, toA_algebraMap, hφ, ← RingHom.comp_apply,
    toA_comp_evalXYZ]

/-- **`z ≡ (y + ∑_{i≤N} aᵢxⁱ)² mod xᴺ`** in `S` (Nagata's defining relation). -/
theorem zS_sub_sq_mem_span (N : ℕ) :
    zS_127 prm - (yS prm + ∑ i ∈ Finset.range (N + 1),
      kS prm (PowerSeries.coeff i prm.w) * xS prm ^ i) ^ 2 ∈ Ideal.span {xS prm ^ N} := by
  cases N with
  | zero => simp
  | succ i =>
    rw [Ideal.mem_span_singleton']
    refine ⟨algebraMap (R_127T prm) (S_127 prm) (R_127.Core.zsElt prm.w (i + 1)), toA_injective prm ?_⟩
    simp only [map_mul, map_sub, map_pow, map_add, map_sum, toA_algebraMap, toA_xS, toA_zS,
      toA_yS, toA_kS]
    rw [← R_127.Core.trunc_eq_sum, mul_comm]
    exact R_127.Core.xA_pow_mul_zs prm.w i

end R_127.N

end DartLean
