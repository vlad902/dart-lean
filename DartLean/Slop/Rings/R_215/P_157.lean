module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_214.Primes
public import DartLean.Slop.Rings.R_215.Def
public import Mathlib.Algebra.DualNumber

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000215 = R_214[X]` is not a (left) UGP ring (`PROP_000157`)

DaRT's witnesses: with `y = x₁ − x₂`, `z = x₃`, `a = y` and `b = y(1 + zX)` generate the same
ideal of `R = R_214[X]`, because `y z² = y x₂ x₃ = 0` gives `a = (1 − zX) b`.  If `a = u b` with `u`
a unit of `R_214[X]`, then `u = u₀ + u₁X + ⋯` with `u₁` nilpotent, and comparing the coefficients of
`1` and `X` gives `y z = n y` with `n = −u₁` nilpotent.

DaRT's grading argument ("the linear part of a nilpotent vanishes") is replaced by ring
homomorphisms out of `S = R_214Base`:

* `σ_k : S → K[ε]`, `x_j ↦ ε` for `j ≤ k`, `x_j ↦ 0` otherwise (= `ρ_k` followed by
  `p ↦ p(ε)`); a nilpotent `n = a/s` has `ρ_k a = 0` (`ρ_k` extends to a field), so `σ_k a = 0`;
* `χ : S → K[ε]`, `x₃ ↦ ε`, all other `x_j ↦ 0`; its `ε`-coefficient is additive in the
  "linear part", so `snd ∘ σ₃ = snd ∘ σ₂ + snd ∘ χ` (`snd_σ_three`), whence `χ(a) = 0`;
* `ψ : S → K[ε₃][ε₁]`, `x₁ ↦ ε₁`, `x₃ ↦ ε₃`, all other `x_j ↦ 0`, with `fst ∘ ψ = χ`.

Clearing the denominator, `y z s = a y` in `S` (`s ∉ 𝔪`).  The `ε₁ε₃`-coefficient of `ψ` of the
left side is `ev(s) ≠ 0`, that of the right side is the `ε`-coefficient of `χ(a)`, which is `0`. -/

namespace R_215

open TrivSqZeroExt DualNumber R_214

variable (prm : R_214.Param.{u})

/-- A family of elements satisfying the defining relations gives a ring hom out of `S`. -/
noncomputable def liftS {T : Type*} [CommRing T] (f : prm.K →+* T) (v : ℕ+ → T)
    (hv : ∀ n : ℕ+, v (n + 1) * (v n - v (n + 1)) = 0) : R_214Base prm →+* T :=
  Ideal.Quotient.lift (I_214 prm) (MvPolynomial.eval₂Hom f v) fun F hF => by
    have hle : I_214 prm ≤ RingHom.ker (MvPolynomial.eval₂Hom f v) := by
      rw [I_214, Ideal.span_le]
      rintro _ ⟨n, rfl⟩
      simp [hv n]
    exact RingHom.mem_ker.mp (hle hF)

theorem liftS_π {T : Type*} [CommRing T] (f : prm.K →+* T) (v : ℕ+ → T)
    (hv : ∀ n : ℕ+, v (n + 1) * (v n - v (n + 1)) = 0) (F : R_214Poly prm) :
    liftS prm f v hv (π_214 prm F) = MvPolynomial.eval₂Hom f v F := rfl

/-- `x₃ ↦ ε`, all other `x_j ↦ 0`. -/
noncomputable def vχ (j : ℕ+) : DualNumber prm.K := if (j : ℕ) = 3 then ε else 0

theorem vχ_rel (n : ℕ+) : vχ prm (n + 1) * (vχ prm n - vχ prm (n + 1)) = 0 := by
  have hn := n.pos
  by_cases h : (n : ℕ) = 2
  · have h1 : vχ prm (n + 1) = ε := by simp [vχ, h]
    have h2 : vχ prm n = 0 := by simp [vχ, h]
    rw [h1, h2, zero_sub, mul_neg, eps_mul_eps, neg_zero]
  · have h1 : vχ prm (n + 1) = 0 := by
      have : (n : ℕ) + 1 ≠ 3 := by omega
      simp [vχ, this]
    rw [h1, zero_mul]

/-- `χ : S → K[ε]`. -/
noncomputable def χ : R_214Base prm →+* DualNumber prm.K :=
  liftS prm (inlHom prm.K prm.K) (vχ prm) (vχ_rel prm)

/-- `x₁ ↦ ε₁`, `x₃ ↦ ε₃`, all other `x_j ↦ 0`. -/
noncomputable def vψ (j : ℕ+) : DualNumber (DualNumber prm.K) :=
  if (j : ℕ) = 1 then ε else if (j : ℕ) = 3 then inl ε else 0

theorem vψ_rel (n : ℕ+) : vψ prm (n + 1) * (vψ prm n - vψ prm (n + 1)) = 0 := by
  have hn := n.pos
  by_cases h : (n : ℕ) = 2
  · have h1 : vψ prm (n + 1) = inl ε := by simp [vψ, h]
    have h2 : vψ prm n = 0 := by simp [vψ, h]
    have h0 : (inl (ε : DualNumber prm.K) : DualNumber (DualNumber prm.K)) * inl ε = 0 := by
      exact TrivSqZeroExt.ext (by simp [eps_mul_eps]) (by simp)
    rw [h1, h2]
    linear_combination -h0
  · have h1 : vψ prm (n + 1) = 0 := by
      have h3 : (n : ℕ) + 1 ≠ 3 := by omega
      simp [vψ, h3]
    rw [h1, zero_mul]

/-- `ψ : S → K[ε₃][ε₁]`. -/
noncomputable def ψ : R_214Base prm →+* DualNumber (DualNumber prm.K) :=
  liftS prm ((inlHom (DualNumber prm.K) (DualNumber prm.K)).comp (inlHom prm.K prm.K)) (vψ prm)
    (vψ_rel prm)

/-- `σ_k : S → K[ε]`, `x_j ↦ ε` for `j ≤ k`. -/
noncomputable def σ (k : ℕ) : R_214Base prm →+* DualNumber prm.K :=
  (Polynomial.aeval (ε : DualNumber prm.K)).toRingHom.comp (ρ prm (k : ℕ∞))

theorem fst_aeval_eps (p : Polynomial prm.K) :
    (Polynomial.aeval (ε : DualNumber prm.K) p).fst = p.eval 0 := by
  have := Polynomial.aeval_algHom_apply (fstHom prm.K prm.K prm.K) (ε : DualNumber prm.K) p
  rw [fstHom_apply, fstHom_apply, fst_eps, Polynomial.coe_aeval_eq_eval] at this
  exact this.symm

theorem fst_σ (k : ℕ) (a : R_214Base prm) : (σ prm k a).fst = ev_214 prm a := by
  rw [σ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fst_aeval_eps,
    eval_zero_ρ]

theorem fst_χ (a : R_214Base prm) : (χ prm a).fst = ev_214 prm a := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm a
  rw [ev_214_π, χ, liftS_π]
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, fst_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, fst_mul, hp, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, vχ]
    split_ifs <;> simp

theorem σ_x (k : ℕ) (j : ℕ+) :
    σ prm k (x_214 prm j) = if (j : ℕ) ≤ k then ε else 0 := by
  rw [σ, RingHom.comp_apply, ρ_x, pt]
  by_cases h : (j : ℕ) ≤ k
  · simp [h]
  · simp [h]

theorem χ_x (j : ℕ+) : χ prm (x_214 prm j) = vχ prm j := by
  simp [χ, x_214, liftS_π]

/-- **The `ε`-coefficients are additive in the linear part**: `σ₃ = σ₂ + χ` on `ε`-parts. -/
theorem snd_σ_three (a : R_214Base prm) :
    (σ prm 3 a).snd = (σ prm 2 a).snd + (χ prm a).snd := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm a
  induction F using MvPolynomial.induction_on with
  | C c => simp [σ, χ, liftS_π, ρ_π, algebraMap_eq_inl]
  | add p q hp hq =>
    simp only [map_add, snd_add, hp, hq]
    ring
  | mul_X p j hp =>
    have hx : π_214 prm (MvPolynomial.X j) = x_214 prm j := rfl
    simp only [map_mul, DualNumber.snd_mul, hx, fst_σ, fst_χ, hp]
    have e0 : ev_214 prm (x_214 prm j) = 0 := by simp [x_214]
    rw [e0, σ_x, σ_x, χ_x, vχ]
    have hj := j.pos
    rcases lt_trichotomy (j : ℕ) 3 with h | h | h
    · have h2 : (j : ℕ) ≤ 2 := by omega
      simp [h2, h.le, h.ne]
    · simp [h]
    · have h2 : ¬ (j : ℕ) ≤ 2 := by omega
      have h3 : ¬ (j : ℕ) ≤ 3 := by omega
      simp [h2, h3, h.ne']

theorem fst_ψ (a : R_214Base prm) : (ψ prm a).fst = χ prm a := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm a
  rw [ψ, χ, liftS_π, liftS_π]
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, fst_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, fst_mul, hp, MvPolynomial.eval₂Hom_X', vψ, vχ]
    congr 1
    split_ifs with h1 h3 h3' <;> first | omega | simp

theorem ψ_xs0 : ψ prm (xs prm 0) = ε := by simp [ψ, xs, x_214, liftS_π, vψ]

theorem ψ_xs1 : ψ prm (xs prm 1) = 0 := by simp [ψ, xs, x_214, liftS_π, vψ]

theorem ψ_xs2 : ψ prm (xs prm 2) = inl ε := by simp [ψ, xs, x_214, liftS_π, vψ]

/-- **`y z ∉ Nil(R_214) · y`**, for `y = x₁ − x₂`, `z = x₃`. -/
theorem mul_ne_nilpotent_mul (n : R_214 prm) (hn : IsNilpotent n) :
    algebraMap (R_214Base prm) (R_214 prm) (xs prm 0 - xs prm 1)
        * algebraMap (R_214Base prm) (R_214 prm) (xs prm 2)
      ≠ n * algebraMap (R_214Base prm) (R_214 prm) (xs prm 0 - xs prm 1) := by
  intro h
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl n
  have hρ : ∀ k : ℕ∞, ρ prm k a = 0 := fun k =>
    θ_mk'_eq_zero prm ((hn.map (θ prm k)).eq_zero)
  have hS : (xs prm 0 - xs prm 1) * xs prm 2 * s = a * (xs prm 0 - xs prm 1) := by
    apply algebraMap_injective prm
    have hspec := IsLocalization.mk'_spec (R_214 prm) a s
    rw [map_mul, map_mul, map_mul, h, ← hspec]
    ring
  have h2 : (ψ prm ((xs prm 0 - xs prm 1) * xs prm 2 * s)).snd.snd
      = (ψ prm (a * (xs prm 0 - xs prm 1))).snd.snd := by rw [hS]
  rw [map_mul, map_mul, map_mul, map_sub, ψ_xs0, ψ_xs1, ψ_xs2, sub_zero] at h2
  simp only [DualNumber.snd_mul, fst_mul, fst_eps, snd_eps, fst_inl, snd_inl,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, fst_ψ] at h2
  have hσ : ∀ k : ℕ, σ prm k a = 0 := fun k => by
    rw [σ, RingHom.comp_apply, hρ, map_zero]
  have hχa : (χ prm a).snd = 0 := by
    have := snd_σ_three prm a
    rw [hσ, hσ, snd_zero, zero_add] at this
    exact this.symm
  simp only [hχa, fst_χ] at h2
  exact s.property ((m_214_eq_ker prm).ge (RingHom.mem_ker.mpr h2))

theorem y_mul_z_mul_z :
    (xs prm 0 - xs prm 1) * xs prm 2 * xs prm 2 = 0 := by
  have r1 := xs_rel prm 1
  have r0 := xs_rel prm 0
  linear_combination (xs prm 0 - xs prm 1) * r1 - xs prm 2 * r0

end R_215

open Polynomial in
/-- **`RING_000215 = R_214[X]` is not a (left) UGP ring** (`PROP_000157`). -/
@[dart_ring_property]
theorem not_P_157_left_R_215 (prm : R_215.Param.{u}) : ¬ P_157.left (R_215 prm) := by
  intro h
  replace h : ∀ a b : Polynomial (R_214 prm),
      {x | ∃ r, x = r * a} = {x | ∃ r, x = r * b} → ∃ u, IsUnit u ∧ a = u * b := h
  set ι := algebraMap (R_214Base prm) (R_214 prm)
  set y : R_214 prm := ι (R_214.xs prm 0 - R_214.xs prm 1)
  set z : R_214 prm := ι (R_214.xs prm 2)
  have hyz2 : C y * C z * C z = 0 := by
    rw [← C_mul, ← C_mul, ← map_mul, ← map_mul, R_215.y_mul_z_mul_z, map_zero, C_0]
  set a : Polynomial (R_214 prm) := C y
  set b : Polynomial (R_214 prm) := C y * (1 + C z * X)
  have hb : b = (1 + C z * X) * a := by ring
  have ha : a = (1 - C z * X) * b := by linear_combination X ^ 2 * hyz2
  have hset : {x | ∃ r, x = r * a} = {x | ∃ r, x = r * b} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * (1 - C z * X), by rw [mul_assoc, ← ha]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * (1 + C z * X), by rw [mul_assoc, ← hb]⟩
  obtain ⟨u, hu, hab⟩ := h a b hset
  rw [Polynomial.isUnit_iff_coeff_isUnit_isNilpotent] at hu
  have hb' : b = C y + C (y * z) * X := by
    simp only [b, C_mul]
    ring
  have hub : u * b = u * C y + u * C (y * z) * X := by rw [hb']; ring
  have h0 := congrArg (fun p => p.coeff 0) hab
  have h1 := congrArg (fun p => p.coeff 1) hab
  simp only [hub, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero, add_zero, a,
    coeff_C_zero, coeff_C_succ] at h0 h1
  have hnil : IsNilpotent (-u.coeff 1) := (hu.2 1 one_ne_zero).neg
  refine R_215.mul_ne_nilpotent_mul prm (-u.coeff 1) hnil ?_
  change y * z = -u.coeff 1 * y
  linear_combination z * h0 - h1

end DartLean
