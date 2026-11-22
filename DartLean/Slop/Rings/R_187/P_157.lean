module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_187.Def
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace DartLean

open MvPolynomial DualNumber TrivSqZeroExt

/-! # `RING_000187 = M₂(R_186)` is not UGP (`PROP_000157`), on either side

`D = R_186 = (1 + fB)⁻¹B`, `B = ℚ[a, b, c]`, `f = a² - a + bc`.  Put `p = bc - 1`, `q = a² - a + 1`
(so `f = p + q`), `x = [[bp, 0], [q, 0]]`, `y = [[p, 0], [q, 0]]`.  Then `Rx = Ry`:
`x = diag(b, 1) y`, and `y = [[c(1+f)⁻¹, p(1+f)⁻¹], [0, 1]] x` since `bc + q = 1 + f`.

Suppose `x = u y` with `u` a unit.  Ring homs out of `D` are ring homs `χ` out of `B` with
`χ(1 + fB)` invertible; we use three kinds, with `ω` a root of `X² - X + 1` (so `ω - ω² = 1`) and
`t t' = 1` in `K = ℚ[X]/(X² - X + 1)`:

* `ψ : D → ℚ[s, τ]`, `(a, b, c) ↦ (sτ, s, τ(1 - sτ))`, which kills `f`.  Units of `ℚ[s, τ]` are
  constants, so `ψ(det u) = λ ∈ ℚ`.
* `φ_t : D → K`, `(a, b, c) ↦ (ω, t, t')`; it equals `ev_{(t, ωt')} ∘ ψ`, so `φ_t(det u) = λ`.
* first-order deformations of `φ_t` into the dual numbers `K[ε]` (which send `f` into `εK`, so
  `1 + fB` to units): `χ_t : c ↦ t'(1 + ε)` gives `p ↦ ε`, `q ↦ 0`, and `χ'_t : a ↦ ω + (2ω-1)ε`
  gives `p ↦ 0`, `q ↦ -3ε`.  Reading off the `ε`-coefficients of `x = u y` gives
  `φ_t(u) = [[t, 0], [0, 1]]`, so `φ_t(det u) = t`.

Hence `λ = t` for both `t = 1` and `t = ω`, i.e. `ω = 1`, contradicting `ω² - ω + 1 = 0`. -/

namespace R_187.UGP

/-- `ℚ(ω)`, `ω² - ω + 1 = 0`. -/
abbrev K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℚ)

/-- The primitive sixth root of unity `ω`. -/
noncomputable def ω : K := AdjoinRoot.root _

theorem ω_sq : ω ^ 2 - ω + 1 = 0 := by
  have := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℚ)
  simpa [ω] using this

instance : Nontrivial K :=
  AdjoinRoot.nontrivial _ (by
    rw [show (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℚ).degree = 2 by compute_degree!]
    decide)

/-- A ring hom `ℚ[a, b, c] → T` inverting `1 + fB` extends to `R_186`. -/
noncomputable def lift {T : Type*} [CommRing T] [Algebra ℚ T] (v : Fin 3 → T)
    (hv : ∀ g : T, IsUnit (1 + g * aeval v R_186.Core.f)) : R_186 →+* T :=
  IsLocalization.lift (M := R_186.Core.S) (g := (aeval v : R_186.Core.Base →ₐ[ℚ] T).toRingHom) (by
    rintro ⟨s, hs⟩
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (R_186.Core.mem_S_iff.mp hs)
    have : s = 1 + g * R_186.Core.f := by rw [hg]; ring
    change IsUnit (aeval v s)
    rw [this, map_add, map_one, map_mul]
    exact hv _)

theorem lift_alg {T : Type*} [CommRing T] [Algebra ℚ T] (v : Fin 3 → T)
    (hv : ∀ g : T, IsUnit (1 + g * aeval v R_186.Core.f)) (z : R_186.Core.Base) :
    lift v hv (algebraMap R_186.Core.Base R_186 z) = aeval v z :=
  IsLocalization.lift_eq _ _

/-- Two ring homs `R_186 → T` agreeing on `a, b, c` agree. -/
theorem hom_ext {T : Type*} [CommRing T] (φ₁ φ₂ : R_186 →+* T)
    (h : ∀ i, φ₁ (algebraMap R_186.Core.Base R_186 (X i)) = φ₂ (algebraMap R_186.Core.Base R_186 (X i))) :
    φ₁ = φ₂ := by
  refine IsLocalization.ringHom_ext R_186.Core.S (MvPolynomial.ringHom_ext (fun r => ?_) h)
  have := Subsingleton.elim ((φ₁.comp (algebraMap R_186.Core.Base R_186)).comp C)
    ((φ₂.comp (algebraMap R_186.Core.Base R_186)).comp C)
  exact congrArg (fun F : ℚ →+* T => F r) this

local notation "P2" => MvPolynomial (Fin 2) ℚ

/-- `ψ : (a, b, c) ↦ (sτ, s, τ(1 - sτ))`. -/
noncomputable def vψ : Fin 3 → P2 := ![X 0 * X 1, X 0, X 1 * (1 - X 0 * X 1)]

theorem vψ_f : aeval vψ R_186.Core.f = 0 := by
  simp [vψ, R_186.Core.f]; ring

noncomputable def ψ : R_186 →+* P2 := lift vψ (fun g => by rw [vψ_f, mul_zero, add_zero]; exact isUnit_one)

/-- The point `φ_t : (a, b, c) ↦ (ω, t, t')`. -/
noncomputable def vφ (t t' : K) : Fin 3 → K := ![ω, t, t']

/-- `χ_t : (a, b, c) ↦ (ω, t, t'(1 + ε))`. -/
noncomputable def vχ (t t' : K) : Fin 3 → K[ε] := ![inl ω, inl t, inl t' * (1 + ε)]

/-- `χ'_t : (a, b, c) ↦ (ω + (2ω - 1)ε, t, t')`. -/
noncomputable def vχ' (t t' : K) : Fin 3 → K[ε] := ![inl ω + inl (2 * ω - 1) * ε, inl t, inl t']

theorem isUnit_one_add_eps (k : K) (g : K[ε]) : IsUnit (1 + g * (inl k * ε)) := by
  rw [isUnit_iff_isUnit_fst]
  simp

theorem vχ_f (t t' : K) (ht : t * t' = 1) : aeval (vχ t t') R_186.Core.f = inl 1 * ε := by
  have h1 := ω_sq
  ext <;> simp only [vχ, R_186.Core.f, Fin.isValue, map_add, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, inl_pow, map_mul, Matrix.cons_val_one, Matrix.cons_val, fst_add, fst_sub, fst_inl, fst_mul, fst_one, fst_eps, add_zero, mul_one, inl_one, one_mul, snd_add, snd_sub, snd_inl, sub_self, TrivSqZeroExt.snd_mul, snd_one, snd_eps, zero_add, smul_eq_mul, MulOpposite.op_one, smul_zero] <;> first | linear_combination h1 + ht | linear_combination ht

theorem vχ'_f (t t' : K) (ht : t * t' = 1) : aeval (vχ' t t') R_186.Core.f = inl (-3) * ε := by
  have h1 := ω_sq
  ext <;> simp only [vχ', inl_sub, inl_mul, inl_one, R_186.Core.f, Fin.isValue, map_add, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, map_mul, Matrix.cons_val_one, Matrix.cons_val, fst_add, fst_sub, fst_pow, fst_inl, fst_mul, fst_one, fst_eps, mul_zero, add_zero, inl_neg, neg_mul, fst_neg, neg_zero, snd_add, snd_sub, snd_pow, Nat.pred_eq_sub_one, Nat.add_one_sub_one, pow_one, snd_inl, TrivSqZeroExt.snd_mul, snd_eps, smul_eq_mul, mul_one, MulOpposite.op_zero, smul_zero, snd_one, sub_self, zero_add, nsmul_eq_mul, Nat.cast_ofNat, snd_neg] <;> first | linear_combination h1 + ht | linear_combination 4 * h1

noncomputable def χ (t t' : K) (ht : t * t' = 1) : R_186 →+* K[ε] :=
  lift (vχ t t') (fun g => by rw [vχ_f t t' ht]; exact isUnit_one_add_eps 1 g)

noncomputable def χ' (t t' : K) (ht : t * t' = 1) : R_186 →+* K[ε] :=
  lift (vχ' t t') (fun g => by rw [vχ'_f t t' ht]; exact isUnit_one_add_eps (-3) g)

/-- The evaluation `ev_t : ℚ[s, τ] → K`, `(s, τ) ↦ (t, ω t')`. -/
noncomputable def ev (t t' : K) : P2 →+* K := (aeval ![t, ω * t'] : P2 →ₐ[ℚ] K).toRingHom

theorem one_sub_ω : ω * (1 - ω) = 1 := by linear_combination -ω_sq

theorem fst_χ (t t' : K) (ht : t * t' = 1) :
    (fstHom ℚ K K).toRingHom.comp (χ t t' ht) = (ev t t').comp ψ := by
  refine hom_ext _ _ fun i => ?_
  simp only [RingHom.comp_apply, χ, ψ, lift_alg, ev]
  fin_cases i <;> simp only [AlgHom.toRingHom_eq_coe, vχ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, aeval_X, Matrix.cons_val_zero, RingHom.coe_coe, fstHom_apply, fst_inl, vψ, map_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, fst_add, fst_one, fst_eps, add_zero, mul_one, map_sub, map_one] <;>
    first
    | linear_combination -ω * ht | linear_combination ω * ht
    | linear_combination t' * ω_sq + ω ^ 2 * t' * ht

theorem fst_χ' (t t' : K) (ht : t * t' = 1) :
    (fstHom ℚ K K).toRingHom.comp (χ' t t' ht) = (ev t t').comp ψ := by
  refine hom_ext _ _ fun i => ?_
  simp only [RingHom.comp_apply, χ', ψ, lift_alg, ev]
  fin_cases i <;> simp only [AlgHom.toRingHom_eq_coe, vχ', inl_sub, inl_mul, inl_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, aeval_X, Matrix.cons_val_zero, RingHom.coe_coe, fstHom_apply, fst_add, fst_inl, fst_mul, fst_sub, fst_one, fst_eps, mul_zero, add_zero, vψ, map_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, map_sub, map_one] <;>
    first
    | linear_combination -ω * ht | linear_combination ω * ht
    | linear_combination t' * ω_sq + ω ^ 2 * t' * ht

/-- `p = bc - 1`. -/
noncomputable def p : R_186 := algebraMap R_186.Core.Base R_186 (X 1 * X 2 - 1)
/-- `q = a² - a + 1`. -/
noncomputable def q : R_186 := algebraMap R_186.Core.Base R_186 (X 0 ^ 2 - X 0 + 1)
/-- `b`. -/
noncomputable def b : R_186 := algebraMap R_186.Core.Base R_186 (X 1)
/-- `c`. -/
noncomputable def c : R_186 := algebraMap R_186.Core.Base R_186 (X 2)

theorem χ_p (t t' : K) (ht : t * t' = 1) : χ t t' ht p = ε := by
  rw [p, χ, lift_alg]; ext <;> simp [vχ, ht]

theorem χ_q (t t' : K) (ht : t * t' = 1) : χ t t' ht q = 0 := by
  have h1 := ω_sq
  rw [q, χ, lift_alg]; ext <;> simp [vχ]; linear_combination h1

theorem χ_b (t t' : K) (ht : t * t' = 1) : χ t t' ht b = inl t := by
  rw [b, χ, lift_alg]; simp [vχ]

theorem χ'_p (t t' : K) (ht : t * t' = 1) : χ' t t' ht p = 0 := by
  rw [p, χ', lift_alg]; ext <;> simp [vχ', ht]

theorem χ'_q (t t' : K) (ht : t * t' = 1) : χ' t t' ht q = inl (-3) * ε := by
  have h1 := ω_sq
  rw [q, χ', lift_alg]; ext <;> simp only [vχ', inl_sub, inl_mul, inl_one, Fin.isValue, map_add, map_sub, map_pow, aeval_X, Matrix.cons_val_zero, map_one, fst_add, fst_sub, fst_pow, fst_inl, fst_mul, fst_one, fst_eps, mul_zero, add_zero, inl_neg, neg_mul, fst_neg, neg_zero, snd_add, snd_sub, snd_pow, Nat.pred_eq_sub_one, Nat.add_one_sub_one, pow_one, snd_inl, TrivSqZeroExt.snd_mul, snd_eps, smul_eq_mul, mul_one, MulOpposite.op_zero, smul_zero, snd_one, sub_self, zero_add, nsmul_eq_mul, Nat.cast_ofNat, snd_neg] <;>
    first | linear_combination h1 | linear_combination 4 * h1

/-- The witness pair. -/
noncomputable def xm : Matrix (Fin 2) (Fin 2) R_186 := !![b * p, 0; q, 0]
noncomputable def ym : Matrix (Fin 2) (Fin 2) R_186 := !![p, 0; q, 0]

theorem f_eq : algebraMap R_186.Core.Base R_186 R_186.Core.f * 1 + 1 = b * c + q := by
  simp only [R_186.Core.f, b, c, q, map_add, map_sub, map_mul, map_pow, map_one]; ring

theorem p_eq : p = b * c - 1 := by
  simp only [p, b, c, map_sub, map_mul, map_one]

theorem span_eq :
    {z : Matrix (Fin 2) (Fin 2) R_186 | ∃ r, z = r * xm} =
      {z | ∃ r, z = r * ym} := by
  obtain ⟨v, hv⟩ := isUnit_mul_add_one R_186.Core.f (Ideal.mem_span_singleton_self _) 1
  have hu' : IsUnit (b * c + q) := f_eq ▸ ⟨v, hv⟩
  set w : R_186 := ↑hu'.unit⁻¹
  have hw : (b * c + q) * w = 1 := hu'.mul_val_inv
  ext z
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r * !![b, 0; 0, 1], ?_⟩
    rw [mul_assoc]; congr 1
    simp only [xm, ym]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨r, rfl⟩
    refine ⟨r * !![c * w, p * w; 0, 1], ?_⟩
    rw [mul_assoc]; congr 1
    simp only [xm, ym]; ext i j; fin_cases i <;> fin_cases j <;> simp
    linear_combination (-p) * hw

/-- The `ε`-coefficient of `w ε`-multiples. -/
theorem snd_mul_eps (z w : K[ε]) : (z * (w * ε)).snd = z.fst * w.fst := by
  simp

theorem snd_mul_eps' (z : K[ε]) : (z * ε).snd = z.fst := by
  simp

theorem not_left : ¬ P_157.left (Matrix (Fin 2) (Fin 2) R_186) := by
  intro h
  obtain ⟨u, hu, hxu⟩ := h xm ym span_eq
  have e00 : b * p = u 0 0 * p + u 0 1 * q := by
    have := congrArg (fun m => m 0 0) hxu
    simpa [xm, ym, Matrix.mul_apply] using this
  have e10 : q = u 1 0 * p + u 1 1 * q := by
    have := congrArg (fun m => m 1 0) hxu
    simpa [xm, ym, Matrix.mul_apply] using this
  have hdet : IsUnit u.det := (Matrix.isUnit_iff_isUnit_det u).mp hu
  obtain ⟨l, -, hl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp (hdet.map ψ)
  -- For every point `t`, `φ_t(det u) = t`, and `φ_t(det u) = ev_t(ψ(det u)) = λ`.
  have key : ∀ t t' : K, (ht : t * t' = 1) → algebraMap ℚ K l = t := by
    intro t t' ht
    have hpt : ∀ z, (χ t t' ht z).fst = ev t t' (ψ z) := fun z =>
      congrArg (fun F : R_186 →+* K => F z) (fst_χ t t' ht)
    have hpt' : ∀ z, (χ' t t' ht z).fst = ev t t' (ψ z) := fun z =>
      congrArg (fun F : R_186 →+* K => F z) (fst_χ' t t' ht)
    -- `χ_t`: `p ↦ ε`, `q ↦ 0`.
    have h00 : ev t t' (ψ (u 0 0)) = t := by
      have := congrArg (fun z => (χ t t' ht z).snd) e00
      simp only [map_add, map_mul, χ_p, χ_q, χ_b, mul_zero, add_zero] at this
      rw [snd_mul_eps', snd_mul_eps', fst_inl] at this
      rw [← hpt]; exact this.symm
    have h10 : ev t t' (ψ (u 1 0)) = 0 := by
      have := congrArg (fun z => (χ t t' ht z).snd) e10
      simp only [map_add, map_mul, χ_p, χ_q, mul_zero, add_zero, snd_zero] at this
      rw [snd_mul_eps'] at this
      rw [← hpt]; exact this.symm
    -- `χ'_t`: `p ↦ 0`, `q ↦ -3ε`.
    have h3u : IsUnit (-3 : K) := by
      have : (-3 : K) = algebraMap ℚ K (-3) := by rw [map_neg, map_ofNat]
      rw [this]; exact (isUnit_iff_ne_zero.mpr (by norm_num)).map _
    have h01 : ev t t' (ψ (u 0 1)) = 0 := by
      have := congrArg (fun z => (χ' t t' ht z).snd) e00
      simp only [map_add, map_mul, χ'_p, χ'_q, mul_zero, zero_add, snd_zero] at this
      rw [snd_mul_eps, fst_inl] at this
      rw [← hpt']
      have h5 := congrArg (fun z : K => z * ((h3u.unit⁻¹ : Kˣ) : K)) this.symm
      rwa [mul_assoc, IsUnit.mul_val_inv, mul_one, zero_mul] at h5
    have h11 : ev t t' (ψ (u 1 1)) = 1 := by
      have := congrArg (fun z => (χ' t t' ht z).snd) e10
      simp only [map_add, map_mul, χ'_p, χ'_q, mul_zero, zero_add] at this
      rw [snd_mul_eps, snd_mul_eps', fst_inl] at this
      rw [← hpt']
      exact (h3u.mul_right_cancel (by rw [one_mul]; exact this.symm)).symm.symm
    have hd : ev t t' (ψ u.det) = t := by
      rw [Matrix.det_fin_two, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
        h00, h01, h10, h11]; ring
    rw [← hd, hl]
    simp [ev]
  have h1 := key 1 1 (one_mul 1)
  have h2 := key ω (1 - ω) one_sub_ω
  have hω : ω = 1 := h2.symm.trans h1
  have := ω_sq
  rw [hω] at this
  norm_num at this

end R_187.UGP

/-- The transpose anti-automorphism of `M₂(R_186)`. -/
noncomputable def R_187.transposeEquiv : R_187 ≃+* R_187ᵐᵒᵖ :=
  Matrix.transposeRingEquiv (Fin 2) R_186

/-- **`RING_000187 = M₂(R_186)` is not left UGP** (`PROP_000157`, DART side `2`). -/
@[dart_ring_property]
theorem not_P_157_left_R_187 : ¬ P_157.left R_187 := R_187.UGP.not_left

/-- **`RING_000187 = M₂(R_186)` is not right UGP** (`PROP_000157`, DART side `3`), from the left
cell along the transpose anti-automorphism. -/
@[dart_ring_property]
theorem not_P_157_right_R_187 : ¬ P_157.right R_187 := fun h =>
  R_187.UGP.not_left (P_157.well_defined R_187.transposeEquiv.symm h)

end DartLean
