module

public import DartLean.Slop.Rings.R_128.Levels

@[expose] public section

namespace DartLean

open Polynomial

namespace R_128

/-! # `C_M` as a subring of `ℤ_[2]`, and Reid's Exercise 2 there

Every `s ∈ C ∖ M` is a **unit of `ℤ_[2]`** — that is exactly what `M = C ∩ 2ℤ_[2]` says — so the
inclusion `C ↪ ℤ_[2]` extends to a ring map

  `emb : R_128 prm = C_M → ℤ_[2]`,

which is injective.  So `RING_000128` is, concretely, the subring `{c/s : c ∈ C, s ∈ C, ‖s‖ = 1}`
of `ℤ_[2]`, and questions about it become questions about `C` plus a `2`-adic norm condition.
Two consequences are recorded here:

* `isUnit_of_norm_emb_eq_one` — `x : C_M` is a unit as soon as `‖emb x‖ = 1`.  (The converse is
  clear; together they say `emb⁻¹(2ℤ_[2])` is the maximal ideal.)
* `sub_one_not_mem_range` — **Reid's Exercise 2 for `C_M`**: `z₀ − 1 ∉ C_M`.  This is
  `Levels.sub_one_not_mem` plus one extra step: if `(z₀ − 1)·s = c` with `c, s ∈ C`, the level-`u`
  coefficient comparison forces the *constant* coefficient of `s` to be even, whence `‖s‖ ≤ 1/2`
  and `s ∈ M` — so the fraction is not allowed. -/

variable (prm : R_128.Param)

theorem isUnit_coe_of_mem_primeCompl {s : subringC prm}
    (hs : s ∈ (maximalIdeal' prm).primeCompl) : IsUnit ((s : ℤ_[2])) := by
  by_contra hu
  exact hs (show (s : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] from
    IsLocalRing.mem_maximalIdeal _ |>.mpr (mem_nonunits_iff.mpr hu))

theorem norm_coe_eq_one_of_mem_primeCompl {s : subringC prm}
    (hs : s ∈ (maximalIdeal' prm).primeCompl) : ‖(s : ℤ_[2])‖ = 1 :=
  PadicInt.isUnit_iff.mp (isUnit_coe_of_mem_primeCompl prm hs)

theorem mem_primeCompl_of_norm_eq_one {c : subringC prm} (h : ‖(c : ℤ_[2])‖ = 1) :
    c ∈ (maximalIdeal' prm).primeCompl := by
  intro hc
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hc))
    (PadicInt.isUnit_iff.mpr h)

/-- **`C_M ↪ ℤ_[2]`.** -/
noncomputable def emb (prm : R_128.Param) : R_128 prm →+* ℤ_[2] :=
  IsLocalization.lift (M := (maximalIdeal' prm).primeCompl)
    (g := (subringC prm).subtype) (fun y => isUnit_coe_of_mem_primeCompl prm y.property)

@[simp] theorem emb_algebraMap (c : subringC prm) :
    emb prm (algebraMap (subringC prm) (R_128 prm) c) = (c : ℤ_[2]) :=
  IsLocalization.lift_eq _ c

/-- Clearing the denominator: every `x : C_M` satisfies `emb x · s = c` for some `c ∈ C` and some
`s ∈ C` of norm `1`. -/
theorem exists_mul_coe_eq (x : R_128 prm) :
    ∃ c s : subringC prm, ‖(s : ℤ_[2])‖ = 1 ∧ emb prm x * (s : ℤ_[2]) = (c : ℤ_[2]) := by
  obtain ⟨⟨c, s⟩, hx⟩ := IsLocalization.mk'_surjective (maximalIdeal' prm).primeCompl x
  refine ⟨c, s, norm_coe_eq_one_of_mem_primeCompl prm s.property, ?_⟩
  have hspec : x * algebraMap (subringC prm) (R_128 prm) (s : subringC prm)
      = algebraMap (subringC prm) (R_128 prm) c := by
    rw [← hx]; exact IsLocalization.mk'_spec _ _ _
  have := congrArg (emb prm) hspec
  simpa using this

theorem emb_injective : Function.Injective (emb prm) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨c, s⟩, hx'⟩ := IsLocalization.mk'_surjective (maximalIdeal' prm).primeCompl x
  have hspec : x * algebraMap (subringC prm) (R_128 prm) (s : subringC prm)
      = algebraMap (subringC prm) (R_128 prm) c := by
    rw [← hx']; exact IsLocalization.mk'_spec _ _ _
  have h0 : emb prm (algebraMap (subringC prm) (R_128 prm) c) = 0 := by
    rw [← hspec, map_mul, hx, zero_mul]
  rw [emb_algebraMap] at h0
  have hc : c = 0 := Subtype.ext h0
  rw [← hx', hc]
  simp

/-- **A `2`-adic unit of `C_M` is a unit of `C_M`.** -/
theorem isUnit_of_norm_emb_eq_one {x : R_128 prm} (h : ‖emb prm x‖ = 1) : IsUnit x := by
  obtain ⟨⟨c, s⟩, hx⟩ := IsLocalization.mk'_surjective (maximalIdeal' prm).primeCompl x
  have hspec : x * algebraMap (subringC prm) (R_128 prm) (s : subringC prm)
      = algebraMap (subringC prm) (R_128 prm) c := by
    rw [← hx]; exact IsLocalization.mk'_spec _ _ _
  have hemb : emb prm x * (s : ℤ_[2]) = (c : ℤ_[2]) := by
    have := congrArg (emb prm) hspec
    simpa using this
  have hcnorm : ‖(c : ℤ_[2])‖ = 1 := by
    rw [← hemb, norm_mul, h, norm_coe_eq_one_of_mem_primeCompl prm s.property, one_mul]
  have hcu : IsUnit (algebraMap (subringC prm) (R_128 prm) c) :=
    IsLocalization.map_units (R_128 prm) (⟨c, mem_primeCompl_of_norm_eq_one prm hcnorm⟩ :
      (maximalIdeal' prm).primeCompl)
  rw [← hspec] at hcu
  exact isUnit_of_mul_isUnit_left hcu

/-! ## Reid's Exercise 2 in `C_M` -/

/-- If `(z₀ − 1)·s = c` with `c, s ∈ C`, then `‖s‖ ≤ 1/2`: comparing the coefficient of `Y_u` at
a level `u` containing both forces `s`'s constant coefficient to be even. -/
theorem norm_le_half_of_mul_sub_one_eq {c s : subringC prm}
    (h : Y prm 0 * (s : ℤ_[2]) = (c : ℤ_[2])) : ‖(s : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ := by
  obtain ⟨r₁, hr₁⟩ := exists_mem_level prm c.property
  obtain ⟨r₂, hr₂⟩ := exists_mem_level prm s.property
  set u : ℕ := max r₁ r₂ with hu
  have hc : (c : ℤ_[2]) ∈ level prm u := level_mono prm (le_max_left _ _) hr₁
  have hs : (s : ℤ_[2]) ∈ level prm u := level_mono prm (le_max_right _ _) hr₂
  obtain ⟨γ, hγ, hγe⟩ := level_le_map prm u hc
  obtain ⟨σ, hσ, hσe⟩ := level_le_map prm u hs
  have hγe' : (aeval (Y prm u) : ℤ[X] →ₐ[ℤ] ℤ_[2]) γ = (c : ℤ_[2]) := hγe
  have hσe' : (aeval (Y prm u) : ℤ[X] →ₐ[ℤ] ℤ_[2]) σ = (s : ℤ_[2]) := hσe
  -- `z₀ − 1 = 2^{n_u} Y_u + k`
  set k : ℤ := (partialSum prm (u + 1) : ℤ) - 1 with hk
  set p₀ : ℤ[X] := Polynomial.monomial 1 ((2 : ℤ) ^ n prm u) + Polynomial.C k with hp₀
  have hp₀e : (aeval (Y prm u) : ℤ[X] →ₐ[ℤ] ℤ_[2]) p₀ = Y prm 0 := by
    rw [hp₀]
    simp only [hk, map_add, Polynomial.aeval_monomial, pow_one, map_pow, map_ofNat,
      map_sub, map_one, map_natCast]
    rw [Y_zero_eq_level prm u]
    push_cast
    ring
  have heq : (aeval (Y prm u) : ℤ[X] →ₐ[ℤ] ℤ_[2]) (p₀ * σ)
      = (aeval (Y prm u) : ℤ[X] →ₐ[ℤ] ℤ_[2]) γ := by
    rw [map_mul, hp₀e, hσe', hγe', h]
  have hpoly : p₀ * σ = γ := aeval_Y_injective prm u heq
  -- coefficient of `X`
  have hcoeff : (2 : ℤ) ^ n prm u * σ.coeff 0 + k * σ.coeff 1 = γ.coeff 1 := by
    have h1 := congrArg (fun f : ℤ[X] => f.coeff 1) hpoly
    simp only [hp₀, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul] at h1
    have h2 : ((Polynomial.monomial 1 ((2 : ℤ) ^ n prm u) * σ).coeff 1)
        = (2 : ℤ) ^ n prm u * σ.coeff 0 := by
      simpa using Polynomial.coeff_monomial_mul σ 1 0 ((2 : ℤ) ^ n prm u)
    rw [h2] at h1
    exact h1
  have hdvdγ : ((2 : ℤ) ^ (n prm u + 1)) ∣ γ.coeff 1 := hγ 1 odd_one
  have hdvdσ : ((2 : ℤ) ^ (n prm u + 1)) ∣ σ.coeff 1 := hσ 1 odd_one
  have hdvd : ((2 : ℤ) ^ (n prm u + 1)) ∣ (2 : ℤ) ^ n prm u * σ.coeff 0 := by
    have : (2 : ℤ) ^ n prm u * σ.coeff 0 = γ.coeff 1 - k * σ.coeff 1 := by linarith [hcoeff]
    rw [this]
    exact dvd_sub hdvdγ (Dvd.dvd.mul_left hdvdσ _)
  have heven : (2 : ℤ) ∣ σ.coeff 0 := by
    rw [pow_succ] at hdvd
    obtain ⟨e, he⟩ := hdvd
    refine ⟨e, ?_⟩
    have hpos : ((2 : ℤ) ^ n prm u) ≠ 0 := by positivity
    have : (2 : ℤ) ^ n prm u * σ.coeff 0 = (2 : ℤ) ^ n prm u * (2 * e) := by
      rw [he]; ring
    exact mul_left_cancel₀ hpos this
  -- split off the constant term
  have hsplit : (s : ℤ_[2]) = ((σ.coeff 0 : ℤ) : ℤ_[2])
      + Y prm u * (aeval (Y prm u) : ℤ[X] →ₐ[ℤ] ℤ_[2]) σ.divX := by
    have hd : (aeval (Y prm u) : ℤ[X] →ₐ[ℤ] ℤ_[2])
        (X * σ.divX + Polynomial.C (σ.coeff 0)) = (s : ℤ_[2]) := by
      rw [Polynomial.X_mul_divX_add σ, hσe']
    rw [← hd]
    simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast]
    ring
  have hn1 : ‖((σ.coeff 0 : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ := by
    obtain ⟨e, he⟩ := heven
    rw [he]
    push_cast
    rw [norm_mul]
    have h2 : ‖(2 : ℤ_[2]) ^ 1‖ = ((2 : ℝ)⁻¹) ^ 1 := R_128.norm_two_pow 1
    rw [pow_one, pow_one] at h2
    calc ‖(2 : ℤ_[2])‖ * ‖((e : ℤ) : ℤ_[2])‖ ≤ ‖(2 : ℤ_[2])‖ * 1 := by
          gcongr; exact PadicInt.norm_le_one _
      _ = (2 : ℝ)⁻¹ := by rw [mul_one, h2]
  have hn2 : ‖Y prm u * (aeval (Y prm u) : ℤ[X] →ₐ[ℤ] ℤ_[2]) σ.divX‖ ≤ (2 : ℝ)⁻¹ := by
    rw [norm_mul]
    have hY : ‖Y prm u‖ ≤ (4 : ℝ)⁻¹ := R_128.norm_sub_one_le prm.n_succ u
    calc ‖Y prm u‖ * ‖(aeval (Y prm u) : ℤ[X] →ₐ[ℤ] ℤ_[2]) σ.divX‖
        ≤ (4 : ℝ)⁻¹ * 1 := by
          gcongr
          exact PadicInt.norm_le_one _
      _ ≤ (2 : ℝ)⁻¹ := by norm_num
  rw [hsplit]
  exact le_trans (PadicInt.nonarchimedean _ _) (max_le hn1 hn2)

/-- **Reid's Exercise 2 for `C_M`: `z₀ − 1 ∉ RING_000128`.** -/
theorem sub_one_not_mem_range : Y prm 0 ∉ Set.range (emb prm) := by
  rintro ⟨x, hx⟩
  obtain ⟨c, s, hs, hcs⟩ := exists_mul_coe_eq prm x
  rw [hx] at hcs
  have := norm_le_half_of_mul_sub_one_eq prm hcs
  rw [hs] at this
  norm_num at this

end R_128

end DartLean
