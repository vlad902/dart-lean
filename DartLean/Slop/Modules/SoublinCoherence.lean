module

public import DartLean.Slop.Rings.R_104.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Basic

@[expose] public section

/-! # Soublin: `(∏_ℕ ℚ⟦t,u⟧)[X]` is not coherent

J.-P. Soublin, *Anneaux et modules cohérents*, J. Algebra 15 (1970) 455–472, Prop. 18 (p. 470),
via Lemme 6 (pp. 458–459).

* `Soublin.fg_inf_of_coherent`: in a coherent commutative ring, `(f) ⊓ (c, d)` is finitely
  generated.
* `Soublin.not_exists_low_degree` (Lemme 6, non-existence): in `S[X]`, `S = ℚ⟦t,u⟧`, no polynomial
  of degree `< a` with constant term `2tuᵃ` lies in `(t - uX) ⊓ (tuᵃ, tᵃ - 2uᵃ)`.  Instead of
  Soublin's real-coefficient induction we substitute `t ↦ αu` with `α = ` the root of `Xᵃ - 2` in
  `AdjoinRoot (Xᵃ - 2)` and compare the `u^{a+1}`-coefficients.
* `Soublin.exists_mem` (Lemme 6, existence, scaled by `2`).
* `Soublin.not_coherent_polynomial_R_104`.
-/

namespace DartLean

namespace Soublin

open Polynomial

section Coherent

/-- In a coherent commutative ring the intersection `(f) ⊓ (c, d)` is finitely generated: it is the
image under `x ↦ x₀ f` of the (finitely generated) relation module of `(f, c, d)`. -/
theorem fg_inf_of_coherent {R : Type*} [CommRing R]
    (h : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) (f c d : R) :
    (Ideal.span {f} ⊓ Ideal.span {c, d}).FG := by
  set v : Fin 3 → R := ![f, c, d] with hv
  set L : (Fin 3 → R) →ₗ[R] R := Fintype.linearCombination R v with hL
  set K : Ideal R := LinearMap.range L with hK
  have hKfg : K.FG := by
    rw [hK, LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
  have := h K hKfg
  have hker : (LinearMap.ker L).FG := by
    simpa [LinearMap.ker_rangeRestrict] using
      Module.FinitePresentation.fg_ker L.rangeRestrict L.surjective_rangeRestrict
  set π : (Fin 3 → R) →ₗ[R] R := (LinearMap.proj 0).smulRight f with hπ
  have hLx : ∀ x : Fin 3 → R, L x = x 0 * f + x 1 * c + x 2 * d := fun x => by
    simp [hL, hv, Fintype.linearCombination_apply, Fin.sum_univ_three]
  suffices heq : Ideal.span {f} ⊓ Ideal.span {c, d} = (LinearMap.ker L).map π by
    rw [heq]; exact hker.map π
  ext y
  simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, hLx, hπ, LinearMap.smulRight_apply,
    LinearMap.proj_apply, smul_eq_mul]
  constructor
  · rintro ⟨hy1, hy2⟩
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hy2
    exact ⟨![x, -a, -b], by simp; linear_combination -hab, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Ideal.mem_span_singleton'.mpr ⟨x 0, rfl⟩,
      Ideal.mem_span_pair.mpr ⟨-x 1, -x 2, by linear_combination -hx⟩⟩

end Coherent


section NonExist

/-- `S = ℚ⟦t,u⟧`. -/
local notation "S" => MvPowerSeries (Fin 2) ℚ

/-- `t ∈ ℚ⟦t,u⟧`. -/
noncomputable abbrev tt : S := MvPowerSeries.X 0
/-- `u ∈ ℚ⟦t,u⟧`. -/
noncomputable abbrev uu : S := MvPowerSeries.X 1

variable (p : ℕ)

/-- `K = ℚ[α]` with `αᵖ = 2`. -/
abbrev K := AdjoinRoot (X ^ p - C (2 : ℚ))

/-- `α = 2^{1/p} ∈ K`. -/
noncomputable abbrev α : K p := AdjoinRoot.root _

variable {p}

theorem α_pow : α p ^ p = 2 := by
  have h := AdjoinRoot.eval₂_root (X ^ p - C (2 : ℚ))
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [sub_eq_zero] at h
  rw [h, map_ofNat]

theorem α_mul_eq_zero {y : K p} (hp : 1 ≤ p) (h : α p * y = 0) : y = 0 := by
  have hs : α p ^ p = α p ^ (p - 1) * α p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have h2 : (2 : K p) * y = 0 := by
    rw [← α_pow, hs, mul_assoc, h, mul_zero]
  have h2' : (2 : K p) = algebraMap ℚ (K p) 2 := (map_ofNat (algebraMap ℚ (K p)) 2).symm
  rw [h2', ← Algebra.smul_def, smul_eq_zero] at h2
  exact h2.resolve_left two_ne_zero

theorem K_nontrivial (hp : 1 ≤ p) : Nontrivial (K p) :=
  AdjoinRoot.nontrivial _ (by
    rw [degree_X_pow_sub_C (by omega)]; exact_mod_cast (show p ≠ 0 by omega))

/-- The substitution values `t ↦ αu`, `u ↦ u`. -/
noncomputable abbrev subVals : Fin 2 → PowerSeries (K p) :=
  ![PowerSeries.C (α p) * PowerSeries.X, PowerSeries.X]

theorem subVals_constantCoeff (s : Fin 2) :
    MvPowerSeries.constantCoeff (subVals (p := p) s) = 0 := by
  fin_cases s
  · exact (by simp : PowerSeries.constantCoeff (PowerSeries.C (α p) * PowerSeries.X) = 0)
  · exact (by simp : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries (K p)) = 0)

theorem hasSubst_subVals : MvPowerSeries.HasSubst (subVals (p := p)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero subVals_constantCoeff

/-- `ψ₀ : ℚ⟦t,u⟧ → K⟦u⟧`, `t ↦ αu`, `u ↦ u`. -/
noncomputable def ψ₀ : S →ₐ[ℚ] PowerSeries (K p) :=
  MvPowerSeries.substAlgHom (hasSubst_subVals (p := p))

theorem ψ₀_t : ψ₀ (p := p) tt = PowerSeries.C (α p) * PowerSeries.X := by
  rw [ψ₀, MvPowerSeries.substAlgHom_X]; rfl

theorem ψ₀_u : ψ₀ (p := p) uu = PowerSeries.X := by
  rw [ψ₀, MvPowerSeries.substAlgHom_X]; rfl

theorem constantCoeff_ψ₀ (f : S) :
    PowerSeries.constantCoeff (ψ₀ (p := p) f) =
      algebraMap ℚ (K p) (MvPowerSeries.constantCoeff f) := by
  have hf : f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
      (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) := by ring
  have h0 : MvPowerSeries.constantCoeff
      (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) = 0 := by simp
  conv_lhs => rw [hf, map_add]
  have h1 : ψ₀ (p := p) (MvPowerSeries.C (MvPowerSeries.constantCoeff f)) =
      algebraMap ℚ _ (MvPowerSeries.constantCoeff f) := by
    have : MvPowerSeries.C (MvPowerSeries.constantCoeff f) =
        algebraMap ℚ S (MvPowerSeries.constantCoeff f) := by
      simp [MvPowerSeries.algebraMap_apply]
    rw [this]; exact (ψ₀ (p := p)).commutes _
  have h2 := MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_subVals (p := p))
    subVals_constantCoeff h0
  rw [h1, map_add]
  rw [ψ₀, MvPowerSeries.coe_substAlgHom]
  erw [h2, add_zero]; exact PowerSeries.constantCoeff_C _

/-- `Φ : S[X] → K[X]⟦u⟧`, `t ↦ αu`, `u ↦ u`, `X ↦ X`. -/
noncomputable def Φ : S[X] →+* PowerSeries (K p)[X] :=
  eval₂RingHom ((PowerSeries.map (C : K p →+* (K p)[X])).comp (ψ₀ (p := p) : S →+* _))
    (PowerSeries.C X)

theorem Φ_C (s : S) : Φ (p := p) (C s) = PowerSeries.map C (ψ₀ (p := p) s) := by
  simp [Φ]

theorem Φ_X : Φ (p := p) X = PowerSeries.C X := by simp [Φ]

theorem constantCoeff_comp_Φ :
    (PowerSeries.constantCoeff).comp (Φ (p := p)) =
      (mapRingHom (algebraMap ℚ (K p))).comp (mapRingHom MvPowerSeries.constantCoeff) := by
  refine Polynomial.ringHom_ext (fun s => ?_) ?_
  · simp only [RingHom.comp_apply, Φ_C, coe_mapRingHom, map_C]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_ψ₀]
  · simp [Φ_X]

theorem map_constantCoeff_comp_Φ :
    (PowerSeries.map (constantCoeff : (K p)[X] →+* K p)).comp (Φ (p := p)) =
      (ψ₀ (p := p) : S →+* _).comp Polynomial.constantCoeff := by
  refine Polynomial.ringHom_ext (fun s => ?_) ?_
  · ext n
    simp [Φ_C, PowerSeries.coeff_map]
  · ext n
    simp [Φ_X]

theorem coeff_Φ_mem (P : S[X]) (n j : ℕ) (h : P.natDegree < n) :
    PowerSeries.coeff j (Φ (p := p) P) ∈ degreeLT (K p) n := by
  rw [P.as_sum_range' n h, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Φ_C, Φ_X, ← map_pow,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_map, mem_degreeLT]
  exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.mp hi)

theorem natDegree_lt_of_mem_degreeLT {R : Type*} [CommRing R] {f : R[X]} {n : ℕ} (hn : 0 < n)
    (h : f ∈ degreeLT R n) : f.natDegree < n := by
  by_cases hf : f = 0
  · simpa [hf] using hn
  · exact (natDegree_lt_iff_degree_lt hf).mpr (mem_degreeLT.mp h)

/-- **Soublin, Lemme 6 (non-existence).**  In `ℚ⟦t,u⟧[X]` there is no identity
`(t - uX) P' = tuᵖ M + (tᵖ - 2uᵖ) N` with `deg P' < p - 1` and `P'(0) = 2uᵖ`, i.e. no polynomial of
degree `< p` with constant term `2tuᵖ` in `(t - uX) ⊓ (tuᵖ, tᵖ - 2uᵖ)`. -/
theorem not_exists_low_degree (hp : 2 ≤ p) (P' M N : S[X]) (hdeg : P'.natDegree < p - 1)
    (h0 : P'.coeff 0 = 2 * uu ^ p)
    (hP : (C tt - C uu * X) * P' = C (tt * uu ^ p) * M + C (tt ^ p - 2 * uu ^ p) * N) :
    False := by
  have := K_nontrivial (p := p) (by omega)
  have hαp : (PowerSeries.C (C (α p)) : PowerSeries (K p)[X]) ^ p = 2 := by
    rw [← map_pow, ← map_pow, α_pow]; rfl
  have key := congrArg (Φ (p := p)) hP
  simp only [map_mul, map_sub, map_add, map_pow, Φ_C, Φ_X, ψ₀_t, ψ₀_u, map_ofNat,
    PowerSeries.map_C, PowerSeries.map_X] at key
  have key2 : PowerSeries.X * (PowerSeries.C (C (α p) - X) * Φ (p := p) P') =
      PowerSeries.X ^ (p + 1) * (PowerSeries.C (C (α p)) * Φ (p := p) M) := by
    rw [map_sub]
    linear_combination key + PowerSeries.X ^ p * Φ (p := p) N * hαp
  have hc := congrArg (PowerSeries.coeff (p + 1)) key2
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_C_mul] at hc
  simp only [le_refl, ite_true, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
  have hq : PowerSeries.constantCoeff (Φ (p := p) M) =
      (M.map MvPowerSeries.constantCoeff).map (algebraMap ℚ (K p)) := by
    rw [← RingHom.comp_apply, constantCoeff_comp_Φ]; rfl
  rw [hq] at hc
  set q₀ := M.map MvPowerSeries.constantCoeff
  set r := PowerSeries.coeff p (Φ (p := p) P')
  have hr : r.natDegree < p - 1 :=
    natDegree_lt_of_mem_degreeLT (by omega) (coeff_Φ_mem P' (p - 1) p hdeg)
  -- `β = α⁻¹`
  set β : K p := algebraMap ℚ (K p) (1 / 2) * α p ^ (p - 1)
  have hβ : β * α p = 1 := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), α_pow,
      show (2 : K p) = algebraMap ℚ (K p) 2 from (map_ofNat _ 2).symm, ← map_mul]
    norm_num
  -- degree bound on `q₀`
  have hq₀deg : q₀.natDegree < p := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℚ (K p)).injective]
    have : q₀.map (algebraMap ℚ (K p)) = C β * ((C (α p) - X) * r) := by
      rw [hc, ← mul_assoc, ← map_mul, hβ, map_one, one_mul]
    rw [this]
    refine (natDegree_C_mul_le _ _).trans_lt ((natDegree_mul_le).trans_lt ?_)
    have h1 : (C (α p) - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    omega
  -- `q₀(α) = 0`, hence `Xᵖ - 2 ∣ q₀`, hence `q₀ = 0`
  have hev := congrArg (eval (α p)) hc
  simp only [eval_mul, eval_sub, eval_C, eval_X, sub_self, zero_mul, eval_map] at hev
  have hq₀α : AdjoinRoot.mk (X ^ p - C (2 : ℚ)) q₀ = 0 := by
    rw [← AdjoinRoot.aeval_eq, aeval_def]
    exact α_mul_eq_zero (by omega) hev.symm
  have hq₀ : q₀ = 0 := eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.mp hq₀α)
    (by rw [natDegree_X_pow_sub_C]; exact hq₀deg)
  rw [hq₀, Polynomial.map_zero, mul_zero] at hc
  -- evaluate at `X = 0`
  have hev0 := congrArg (eval 0) hc
  simp only [eval_mul, eval_sub, eval_C, eval_X, sub_zero, eval_zero] at hev0
  have hr0 : r.coeff 0 = 2 := by
    have : r.coeff 0 = PowerSeries.coeff p
        (PowerSeries.map (constantCoeff : (K p)[X] →+* K p) (Φ (p := p) P')) := by
      rw [PowerSeries.coeff_map]; rfl
    rw [this, ← RingHom.comp_apply, map_constantCoeff_comp_Φ, RingHom.comp_apply,
      constantCoeff_apply, h0]
    simp only [map_mul, map_pow, map_ofNat]
    rw [show (2 : PowerSeries (K p)) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
    erw [ψ₀_u]; simp [PowerSeries.coeff_X_pow]
  rw [← coeff_zero_eq_eval_zero, hr0] at hev0
  have h2 := α_mul_eq_zero (by omega) hev0
  rw [show (2 : K p) = algebraMap ℚ (K p) 2 from (map_ofNat _ 2).symm,
    map_eq_zero_iff _ (algebraMap ℚ (K p)).injective] at h2
  norm_num at h2

section Existence

/-- **Soublin, Lemme 6 (existence), scaled by `2`.** -/
theorem exists_identity {p : ℕ} (hp : 1 ≤ p) :
    ∃ P' : S[X], (C tt - C uu * X) * P' =
      C (tt * uu ^ p) * (2 - X ^ p) + C (tt ^ p - 2 * uu ^ p) * (C uu * X) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  set G : S[X] := ∑ i ∈ Finset.range (m + 1), C tt ^ i * (C uu * X) ^ (m + 1 - 1 - i)
  have hG : G * (C tt - C uu * X) = C tt ^ (m + 1) - (C uu * X) ^ (m + 1) := geom_sum₂_mul _ _ _
  refine ⟨2 * C uu ^ (m + 1) + C tt * (G - C tt ^ m), ?_⟩
  simp only [map_mul, map_sub, map_pow, map_ofNat]
  linear_combination C tt * hG

theorem two_ne_zero' : (2 : S) ≠ 0 := fun h => by
  have := congrArg MvPowerSeries.constantCoeff h
  rw [map_ofNat, map_zero] at this
  norm_num at this

end Existence

section Main

/-- The constant embedding `ℚ⟦t,u⟧ → R_104`. -/
noncomputable def κ : S →+* R_104 where
  toFun s _ := s
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `n`-th projection `R_104 → ℚ⟦t,u⟧`. -/
noncomputable def ev (n : ℕ) : R_104 →+* S where
  toFun x := x n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem ev_apply (n : ℕ) (x : R_104) : ev n x = x n := rfl

@[simp] theorem κ_apply (s : S) (n : ℕ) : κ s n = s := rfl

/-- Soublin's elements `a, b, c, d ∈ R_104` (coordinates `t, -u, tuⁿ, tⁿ - 2uⁿ`). -/
noncomputable def aA : R_104 := fun _ => tt
/-- See `aA`. -/
noncomputable def bA : R_104 := fun _ => -uu
/-- See `aA`. -/
noncomputable def cA : R_104 := fun n => tt * uu ^ n
/-- See `aA`. -/
noncomputable def dA : R_104 := fun n => tt ^ n - 2 * uu ^ n

/-- Every element of an ideal generated by polynomials of degree `≤ g` has the same constant term as
some element of the ideal of degree `≤ g`. -/
theorem exists_low_degree_of_mem_span {R : Type*} [CommRing R] (T : Finset R[X]) (x : R[X])
    (hx : x ∈ Ideal.span (T : Set R[X])) :
    ∃ y ∈ Ideal.span (T : Set R[X]), y.natDegree ≤ T.sup natDegree ∧ y.coeff 0 = x.coeff 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨x, Ideal.subset_span hx, Finset.le_sup (f := natDegree) hx, rfl⟩
  | zero => exact ⟨0, zero_mem _, by simp, rfl⟩
  | add x z _ _ hx hz =>
    obtain ⟨y₁, h₁, d₁, c₁⟩ := hx
    obtain ⟨y₂, h₂, d₂, c₂⟩ := hz
    exact ⟨y₁ + y₂, add_mem h₁ h₂, (natDegree_add_le _ _).trans (max_le d₁ d₂), by
      simp [c₁, c₂]⟩
  | smul r x _ hx =>
    obtain ⟨y, h, d, c⟩ := hx
    exact ⟨C (r.coeff 0) * y, Ideal.mul_mem_left _ _ h, (natDegree_C_mul_le _ _).trans d, by
      simp [c, mul_coeff_zero]⟩

theorem natDegree_t_sub_uX : (C tt - C uu * X : S[X]).natDegree = 1 := by
  have hu : (uu : S) ≠ 0 := MvPowerSeries.X_ne_zero _
  rw [natDegree_sub_eq_right_of_natDegree_lt] <;> rw [natDegree_C_mul_X _ hu]
  simp

/-- **Soublin, Prop. 18.** `R_104[X] = (∏_ℕ ℚ⟦t,u⟧)[X]` is not coherent. -/
theorem not_coherent_polynomial_R_104 : ¬ P_87.left (Polynomial R_104) := by
  intro h
  obtain ⟨T, hT⟩ := fg_inf_of_coherent h (C aA + C bA * X) (C cA) (C dA)
  set g := T.sup natDegree
  set p := g + 2 with hp
  -- the existence element, placed in coordinate `p`
  obtain ⟨P', hP'⟩ := exists_identity (p := p) (by omega)
  set e : R_104 := (Pi.single p (1 : S) : ℕ → S)
  have he : ∀ (x : R_104) (s : S), x p = s → C e * C (κ s) = C e * C x := by
    intro x s hx
    rw [← C_mul, ← C_mul]
    congr 1
    funext n
    change (Pi.single p (1 : S) : ℕ → S) n * s = (Pi.single p (1 : S) : ℕ → S) n * x n
    rcases eq_or_ne n p with rfl | hn
    · rw [hx]
    · simp [Pi.single_eq_of_ne hn]
  have h1 := he aA tt rfl
  have h2 := he bA (-uu) rfl
  have h3 := he cA (tt * uu ^ p) rfl
  have h4 := he dA (tt ^ p - 2 * uu ^ p) rfl
  rw [map_neg, C_neg] at h2
  set Q : R_104[X] := C e * Polynomial.map κ ((C tt - C uu * X) * P') with hQ
  have hQ1 : Q ∈ Ideal.span {C aA + C bA * X} := by
    refine Ideal.mem_span_singleton'.mpr ⟨C e * Polynomial.map κ P', ?_⟩
    rw [hQ, Polynomial.map_mul]
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X]
    linear_combination (-(Polynomial.map κ P')) * h1 - Polynomial.map κ P' * X * h2
  have hQ2 : Q ∈ Ideal.span {C cA, C dA} := by
    refine Ideal.mem_span_pair.mpr ⟨C e * (2 - X ^ p), C e * (C (κ uu) * X), ?_⟩
    rw [hQ, hP']
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, map_C, map_X,
      Polynomial.map_pow, Polynomial.map_ofNat]
    linear_combination (-(2 - X ^ p)) * h3 - C (κ uu) * X * h4
  have hQ0 : Q.coeff 0 p = 2 * tt * uu ^ p := by
    rw [hQ, hP', coeff_C_mul, coeff_map]
    change (Pi.single p (1 : S) : ℕ → S) p * _ = _
    simp only [Pi.single_eq_same, map_mul, map_pow, map_sub, coeff_add, mul_coeff_zero,
      coeff_C_zero, coeff_sub, coeff_ofNat_zero, coeff_X_pow, reduceCtorEq, ↓reduceIte, sub_zero,
      coeff_X_zero, mul_zero, add_zero, κ_apply, one_mul]
    rw [← C_pow, coeff_C_zero]
    ring
  -- reduce to degree `≤ g`
  obtain ⟨y, hy, hyd, hy0⟩ := exists_low_degree_of_mem_span T Q (hT ▸ ⟨hQ1, hQ2⟩)
  rw [hT] at hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hy.1
  obtain ⟨M, N, hMN⟩ := Ideal.mem_span_pair.mp hy.2
  -- project to coordinate `p`
  set π := Polynomial.mapRingHom (ev p)
  have hπ1 : π y = (C tt - C uu * X) * π z := by
    rw [← hz, map_mul, mul_comm]
    congr 1
    simp [π, aA, bA, sub_eq_add_neg]
    ring
  have hπ2 : π y = C (tt * uu ^ p) * π M + C (tt ^ p - 2 * uu ^ p) * π N := by
    rw [← hMN]
    simp [π, cA, dA, mul_comm]
  have hπ0 : (π y).coeff 0 = tt * (2 * uu ^ p) := by
    simp only [π, coe_mapRingHom, coeff_map, hy0]
    change Q.coeff 0 p = _
    rw [hQ0]; ring
  have hz0 : (π z).coeff 0 = 2 * uu ^ p := by
    rw [hπ1, mul_coeff_zero] at hπ0
    simp only [coeff_sub, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, sub_zero] at hπ0
    exact mul_left_cancel₀ (MvPowerSeries.X_ne_zero _) hπ0
  have hz_ne : π z ≠ 0 := fun h0 => by
    rw [h0, coeff_zero] at hz0
    exact mul_ne_zero two_ne_zero' (pow_ne_zero _ (MvPowerSeries.X_ne_zero _)) hz0.symm
  have hdeg : (π z).natDegree < p - 1 := by
    have h1 : (π y).natDegree ≤ g := (natDegree_map_le).trans hyd
    rw [hπ1, natDegree_mul (by intro h0; simpa [h0] using natDegree_t_sub_uX) hz_ne,
      natDegree_t_sub_uX] at h1
    omega
  exact not_exists_low_degree (by omega) (π z) (π M) (π N) hdeg hz0 (hπ1 ▸ hπ2)

end Main

end NonExist

end Soublin

end DartLean
