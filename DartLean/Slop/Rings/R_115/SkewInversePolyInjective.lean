module

public import DartLean.Slop.Rings.R_115.SkewInversePolyNotInjective
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.Injective

@[expose] public section

namespace DartLean

open Finset

/-! # `ₛE` is an injective left `S`-module and `S = End(ₛE)` (Dischinger–Müller (8), (10))

For a field `K`, an injective endomorphism `α` and an `α`-section `β` with `β 1 = 1`, let
`S = K[[X; α]]` (`LeftSkewPowerSeries K α`) and `E = [X⁻¹]K` (`SkewInversePoly K α β`).  This file
proves the three facts about the **left** module `ₛE` that Faith's Lemma 1
(`DartLean/Slop/Idealization/TrivSqZeroExtSelfInjective.lean`) needs to make `S ⋉ E` left self-injective:

* `SkewInversePoly.injective_left` — **Dischinger–Müller (8)**, p. 1225: `ₛE` is injective.
  Baer's criterion: a nonzero left ideal `I` of `S` contains `Xᵐ` for `m` the least order of an
  element of `I` (an element of order `m` is `h Xᵐ` with `h₀ ≠ 0`, and such an `h` has a left
  inverse, `LeftSkewPowerSeries.linv_mul`), and every element of `I` is a left multiple of `Xᵐ`;
  a map `I → E` is then extended by dividing its value at `Xᵐ` by `Xᵐ`, i.e. shifting it up by
  `m` (`SkewInversePoly.shiftUp`).
* `SkewInversePoly.exists_eq_op_smul` — **Dischinger–Müller (10)**, pp. 1226–1227: every left
  `S`-endomorphism `φ` of `E` is right multiplication by some `s ∈ S`.  Since
  `φ(e)ₘ = φ(Xᵐ e)₀` and `(Xᵐ e)_h = e_{m+h}`, `φ` is determined by the additive maps
  `ψ_h(c) := φ(X⁻ʰ c)₀`, which satisfy `ψ_h(c · αʰ(k)) = ψ_h(c) · k`.  The paper's dimension count
  (the restriction `K Xʰ → Hom_K(X⁻ʰK, K)` between spaces of dimension `nʰ`) is the field lemma
  `R_115.exists_eq_map_mul`: when `K` is finite-dimensional over `αʰ(K)`, each such `ψ_h` is
  `c ↦ βʰ(c · t_h)` for some `t_h`, and `s := ∑ t_h Xʰ` works.  **This is the one place where
  `[K : α(K)] < ∞` is used**, via the hypothesis that each `K / αʰ(K)` is finite-dimensional.
* `SkewInversePoly.eq_zero_of_forall_op_smul_eq_zero` — `E_S` is faithful.
-/

namespace R_115

variable {K : Type*} [Field K]

/-- The `a(K)`-linear functional `c ↦ a(μ c)` attached to an additive `μ : K → K` with
`μ(c · a k) = μ(c) · k`. -/
noncomputable def toDual (a : K →+* K) (μ : K → K) (hadd : ∀ x y, μ (x + y) = μ x + μ y)
    (hμ : ∀ c k, μ (c * a k) = μ c * k) : Module.Dual a.fieldRange K where
  toFun c := ⟨a (μ c), RingHom.mem_fieldRange_self a _⟩
  map_add' x y := Subtype.ext (by simp [hadd])
  map_smul' f c := by
    obtain ⟨k, hk⟩ := RingHom.mem_fieldRange.1 f.property
    refine Subtype.ext ?_
    change a (μ ((f : K) * c)) = (f : K) * a (μ c)
    rw [← hk, mul_comm, hμ, map_mul, mul_comm]

@[simp] theorem coe_toDual_apply (a : K →+* K) (μ : K → K) (hadd) (hμ) (c : K) :
    ((toDual a μ hadd hμ c : a.fieldRange) : K) = a (μ c) := rfl

/-- **The dimension count of Dischinger–Müller (10)**, abstracted.  Let `a` be an endomorphism of
the field `K` with `K` finite-dimensional over `a(K)`, and `γ` an additive map with
`γ(k' · a k) = γ(k') · k` and `γ 1 ≠ 0`.  Then every additive `ψ` with `ψ(c · a k) = ψ(c) · k` is
`c ↦ γ(c · t)` for some `t`: the `a(K)`-linear map `t ↦ (c ↦ a(γ(c t)))` from `K` to its
`a(K)`-dual is injective, hence surjective by dimension. -/
theorem exists_eq_map_mul (a : K →+* K) [FiniteDimensional a.fieldRange K] (γ : K → K)
    (hγadd : ∀ x y, γ (x + y) = γ x + γ y) (hγ : ∀ k' k, γ (k' * a k) = γ k' * k)
    (hγ1 : γ 1 ≠ 0) (ψ : K → K) (hψadd : ∀ x y, ψ (x + y) = ψ x + ψ y)
    (hψ : ∀ c k, ψ (c * a k) = ψ c * k) : ∃ t, ∀ c, ψ c = γ (c * t) := by
  let T : K →ₗ[a.fieldRange] Module.Dual a.fieldRange K :=
    { toFun := fun t => toDual a (fun c => γ (c * t)) (fun x y => by rw [add_mul, hγadd])
        (fun c k => by rw [mul_right_comm, hγ])
      map_add' := fun t t' => by
        ext c
        simp [mul_add, hγadd]
      map_smul' := fun f t => by
        obtain ⟨k, hk⟩ := RingHom.mem_fieldRange.1 f.property
        ext c
        change a (γ (c * ((f : K) * t))) = (f : K) * a (γ (c * t))
        rw [← hk, mul_left_comm, mul_comm, hγ, map_mul, mul_comm] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    by_contra hne
    have := congrArg (fun l : Module.Dual a.fieldRange K => ((l t⁻¹ : a.fieldRange) : K)) ht
    simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero] at this
    change a (γ (t⁻¹ * t)) = 0 at this
    rw [inv_mul_cancel₀ hne, map_eq_zero] at this
    exact hγ1 this
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 hinj
  obtain ⟨t, ht⟩ := hsurj (toDual a ψ hψadd hψ)
  refine ⟨t, fun c => ?_⟩
  have := congrArg (fun l : Module.Dual a.fieldRange K => ((l c : a.fieldRange) : K)) ht
  change a (γ (c * t)) = a (ψ c) at this
  exact (a.injective this).symm

end R_115

namespace LeftSkewPowerSeries

open SkewInversePoly

variable {K : Type*} [Field K] {α : K →+* K}

theorem coeff_mul_monomial_one (h : LeftSkewPowerSeries K α) (m n : ℕ) :
    (h * monomial m 1).coeff n = if m ≤ n then h.coeff (n - m) else 0 := by
  rw [coeff_mul]
  by_cases hm : m ≤ n
  · rw [Finset.sum_eq_single (n - m, m)]
    · simp [hm]
    · rintro ⟨p, q⟩ hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      have hq : q ≠ m := by
        rintro rfl
        exact hne (by simp only [Prod.mk.injEq, and_true]; omega)
      simp [hq]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (show n - m + m = n by omega)) hmem
  · rw [Finset.sum_eq_zero]
    · simp [hm]
    rintro ⟨p, q⟩ hpq
    rw [Finset.mem_antidiagonal] at hpq
    have hq : q ≠ m := by omega
    simp [hq]

/-- Division by `Xᵐ` on the right: the series `∑ⱼ x_{j+m} Xʲ`. -/
def divMonomial (m : ℕ) (x : LeftSkewPowerSeries K α) : LeftSkewPowerSeries K α :=
  ofCoeff fun j => x.coeff (j + m)

theorem divMonomial_mul {m : ℕ} {x : LeftSkewPowerSeries K α} (hx : ∀ d < m, x.coeff d = 0) :
    divMonomial m x * monomial m 1 = x := by
  ext n
  rw [coeff_mul_monomial_one]
  split_ifs with h
  · simp [divMonomial, Nat.sub_add_cancel h]
  · exact (hx n (by omega)).symm

/-- The coefficients of a left inverse of `h` (when `h₀ ≠ 0` and `α` is injective), by the usual
recursion `u_d αᵈ(h₀) = -∑_{i<d} uᵢ αⁱ(h_{d-i})`. -/
noncomputable def invCoeff (h : LeftSkewPowerSeries K α) : ℕ → K
  | 0 => (h.coeff 0)⁻¹
  | d + 1 => -(∑ i : Fin (d + 1), invCoeff h i * (⇑α)^[i] (h.coeff (d + 1 - i))) /
      (⇑α)^[d + 1] (h.coeff 0)
decreasing_by exact i.isLt

/-- A series with nonzero constant coefficient has a left inverse. -/
theorem linv_mul (hα : Function.Injective α) {h : LeftSkewPowerSeries K α}
    (h0 : h.coeff 0 ≠ 0) : ofCoeff (invCoeff h) * h = 1 := by
  ext d
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (ofCoeff (invCoeff h) : LeftSkewPowerSeries K α).coeff i * (⇑α)^[i] (h.coeff j))]
  cases d with
  | zero =>
    simp [invCoeff, h0]
  | succ d =>
    rw [Finset.sum_range_succ, coeff_ofCoeff, Nat.sub_self, coeff_one]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have hne : (⇑α)^[d + 1] (h.coeff 0) ≠ 0 := by
      intro hz
      exact h0 ((hα.iterate (d + 1)) (by rw [hz, _root_.iterate_map_zero]))
    rw [invCoeff, div_mul_cancel₀ _ hne, Fin.sum_univ_eq_sum_range
      (fun i => invCoeff h i * (⇑α)^[i] (h.coeff (d + 1 - i))) (d + 1)]
    ring

end LeftSkewPowerSeries

namespace SkewInversePoly

open LeftSkewPowerSeries

variable {K : Type*} [Field K] {α : K →+* K} {β : AlphaSection K α}

theorem single_add (h : ℕ) (x y : K) :
    (single h (x + y) : SkewInversePoly K α β) = single h x + single h y := by
  ext i
  simp only [coeff_single, coeff_add]
  split_ifs <;> simp

theorem coeff_sum {ι : Type*} (s : Finset ι) (F : ι → SkewInversePoly K α β) (i : ℕ) :
    (∑ j ∈ s, F j).coeff i = ∑ j ∈ s, (F j).coeff i := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- `e = ∑_{h ≤ N} X⁻ʰ e_h` once `e` vanishes past `N`. -/
theorem eq_sum_single {e : SkewInversePoly K α β} {N : ℕ} (hN : ∀ i, N < i → e.coeff i = 0) :
    e = ∑ h ∈ Finset.range (N + 1), single h (e.coeff h) := by
  ext i
  rw [coeff_sum]
  simp only [coeff_single]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · exact hN i (by simp at hi; omega)

/-- Left multiplication by `Xᵐ` shifts down by `m`: `(Xᵐ e)ⱼ = e_{j+m}`. -/
theorem coeff_monomial_one_smul (m : ℕ) (e : SkewInversePoly K α β) (j : ℕ) :
    ((monomial m (1 : K) : LeftSkewPowerSeries K α) • e).coeff j = e.coeff (j + m) := by
  rw [smul_def, coeff_leftAct (N := e.bound + m) _
    (fun i hi => coeff_eq_zero_of_bound_lt (by omega)), Finset.sum_eq_single m]
  · simp [add_comm]
  · intro d _ hd
    simp [hd]
  · intro hmem
    exact absurd (Finset.mem_range.2 (by omega)) hmem

/-- `C k · X⁻ʰ c = X⁻ʰ (αʰ(k) c)`. -/
theorem C_smul_single (k : K) (h : ℕ) (c : K) :
    (C k : LeftSkewPowerSeries K α) • (single h c : SkewInversePoly K α β)
      = single h ((⇑α)^[h] k * c) := by
  ext m
  rw [smul_def, coeff_leftAct_single, coeff_single]
  by_cases hm : m ≤ h
  · by_cases hmh : h = m
    · subst hmh
      simp
    · have : h - m ≠ 0 := by omega
      simp [hm, hmh, this]
  · have : h ≠ m := by omega
    simp [hm, this]

theorem coeff_zero_C_smul (k : K) (e : SkewInversePoly K α β) :
    ((C k : LeftSkewPowerSeries K α) • e).coeff 0 = k * e.coeff 0 := by
  rw [smul_def, coeff_leftAct (N := e.bound) _ (fun i hi => coeff_eq_zero_of_bound_lt hi),
    Finset.sum_eq_single 0]
  · simp
  · intro d _ hd
    simp [hd]
  · intro hmem
    exact absurd (Finset.mem_range.2 (by omega)) hmem

/-- `X⁻ᵐ e`: the shift of `e` up by `m`. -/
noncomputable def shiftUp (m : ℕ) (e : SkewInversePoly K α β) : SkewInversePoly K α β :=
  ⟨e.toFinsupp.mapDomain (· + m)⟩

theorem coeff_shiftUp_add (m : ℕ) (e : SkewInversePoly K α β) (i : ℕ) :
    (shiftUp m e).coeff (i + m) = e.coeff i :=
  Finsupp.mapDomain_apply_of_injective (add_left_injective m) _ i

theorem monomial_one_smul_shiftUp (m : ℕ) (e : SkewInversePoly K α β) :
    (monomial m (1 : K) : LeftSkewPowerSeries K α) • shiftUp m e = e := by
  ext j
  rw [coeff_monomial_one_smul, coeff_shiftUp_add]

/-- **Dischinger–Müller (8)**, p. 1225: `ₛE` is an injective left `S`-module. -/
theorem injective_left (hα : Function.Injective α) :
    Module.Injective (LeftSkewPowerSeries K α) (SkewInversePoly K α β) := by
  classical
  refine Module.Baer.injective ?_
  intro I g
  by_cases hI : ∃ m, ∃ f ∈ I, (f : LeftSkewPowerSeries K α).coeff m ≠ 0
  · let m := Nat.find hI
    obtain ⟨f, hfI, hfm⟩ := Nat.find_spec hI
    have hlow : ∀ x ∈ I, ∀ d < m, (x : LeftSkewPowerSeries K α).coeff d = 0 := by
      intro x hx d hd
      by_contra hne
      exact Nat.find_min hI hd ⟨x, hx, hne⟩
    have hmono : (monomial m (1 : K) : LeftSkewPowerSeries K α) ∈ I := by
      have hf : divMonomial m f * monomial m 1 = f := divMonomial_mul (hlow f hfI)
      have h0 : (divMonomial m f).coeff 0 ≠ 0 := by simpa [divMonomial] using hfm
      have : monomial m (1 : K) = ofCoeff (invCoeff (divMonomial m f)) * f := by
        calc monomial m (1 : K) = ofCoeff (invCoeff (divMonomial m f)) *
              (divMonomial m f * monomial m 1) := by rw [← mul_assoc, linv_mul hα h0, one_mul]
          _ = _ := by rw [hf]
      rw [this]
      exact I.smul_mem _ hfI
    refine ⟨LinearMap.toSpanSingleton _ _ (shiftUp m (g ⟨_, hmono⟩)), fun x hx => ?_⟩
    rw [LinearMap.toSpanSingleton_apply]
    have hx' : x = divMonomial m x • monomial m (1 : K) :=
      (divMonomial_mul (hlow x hx)).symm
    have hsub : (⟨x, hx⟩ : I) = divMonomial m x • ⟨_, hmono⟩ := Subtype.ext hx'
    rw [hsub, map_smul]
    conv_lhs => rw [hx', smul_eq_mul, mul_smul, monomial_one_smul_shiftUp]
  · simp only [not_exists, not_and, not_not] at hI
    refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := LeftSkewPowerSeries.ext fun n => by simpa using hI n x hx
    have : (⟨x, hx⟩ : I) = 0 := Subtype.ext hx0
    rw [this, map_zero, LinearMap.zero_apply]

/-- **Dischinger–Müller (10)**, pp. 1226–1227: every left `S`-endomorphism of `E` is right
multiplication by an element of `S`, provided each `K / αʰ(K)` is finite-dimensional (the paper's
`[K : α(K)] = n < ∞`). -/
theorem exists_eq_op_smul (hβ1 : β 1 = 1)
    (hfin : ∀ h : ℕ, FiniteDimensional (α ^ h).fieldRange K)
    (φ : SkewInversePoly K α β →ₗ[LeftSkewPowerSeries K α] SkewInversePoly K α β) :
    ∃ s : LeftSkewPowerSeries K α, ∀ e, φ e = MulOpposite.op s • e := by
  have hγ1 : ∀ h : ℕ, (⇑β)^[h] 1 = 1 := fun h => Function.iterate_fixed hβ1 h
  have ht : ∀ h : ℕ, ∃ t : K, ∀ c, (φ (single h c)).coeff 0 = (⇑β)^[h] (c * t) := by
    intro h
    have := hfin h
    refine R_115.exists_eq_map_mul (α ^ h) ((⇑β)^[h]) (β.iterate_map_add h)
      (fun k' k => by rw [RingHom.coe_pow, β.iterate_map_mul_alpha]) (by rw [hγ1]; exact one_ne_zero)
      (fun c => (φ (single h c)).coeff 0) (fun x y => by rw [single_add, map_add, coeff_add])
      (fun c k => ?_)
    rw [RingHom.coe_pow, mul_comm c, ← C_smul_single, map_smul, coeff_zero_C_smul, mul_comm]
  choose t ht using ht
  refine ⟨ofCoeff t, fun e => ?_⟩
  ext m
  rw [op_smul_def]
  have hN : ∀ i, e.bound < i → e.coeff i = 0 := fun i hi => coeff_eq_zero_of_bound_lt hi
  set e' : SkewInversePoly K α β := (monomial m (1 : K) : LeftSkewPowerSeries K α) • e with he'
  have hN' : ∀ i, e.bound < i → e'.coeff i = 0 := fun i hi => by
    rw [he', coeff_monomial_one_smul]
    exact hN _ (by omega)
  have h1 : (φ e).coeff m = (φ e').coeff 0 := by
    rw [he', map_smul, coeff_monomial_one_smul, zero_add]
  rw [h1, eq_sum_single hN', map_sum, coeff_sum, coeff_rightAct _ hN]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ht, he', coeff_monomial_one_smul, coeff_ofCoeff, add_comm d m]

/-- `E_S` is faithful: if `e · s = 0` for every `e ∈ E` then `s = 0`. -/
theorem eq_zero_of_forall_op_smul_eq_zero (hβ1 : β 1 = 1) (s : LeftSkewPowerSeries K α)
    (hs : ∀ e : SkewInversePoly K α β, MulOpposite.op s • e = 0) : s = 0 := by
  ext d
  by_contra hne
  have h := congrArg (fun e : SkewInversePoly K α β => e.coeff 0)
    (hs (single d (s.coeff d)⁻¹))
  simp only [op_smul_def, coeff_rightAct_single, coeff_zero, Nat.zero_le, ↓reduceIte,
    Nat.sub_zero] at h
  rw [inv_mul_cancel₀ hne, Function.iterate_fixed hβ1] at h
  exact one_ne_zero h

end SkewInversePoly

end DartLean
