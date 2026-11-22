module

public import DartLean.Slop.Rings.R_124.Quadrant
public import DartLean.RingProperties.P_125.Def
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

namespace DartLean

open AddMonoidAlgebra

/-! # `RING_000124` (Cohn's `F₂[Γ]`) is a Jacobson ring (`PROP_000125`)

Route (Q5 plan, avoiding Goldman primes).  Let `T = F₂[ℚ≥0²] ⊇ R` and `u = X^{(1,1)}`.

* `T` is integral over `F₂[x, y]`, hence Jacobson (`R_124.Core.isJacobsonRing_T124`), and every maximal
  ideal `𝔐` of `T` contracts to a maximal ideal of `R`: `T/𝔐` is integral over the finite field
  `F₂[x,y]/(𝔐 ∩ F₂[x,y])` (Nullstellensatz), so the image of `R` in it is a domain integral over
  `F₂`, i.e. a field (`isMaximal_comap_iota`).
* A prime `P ∋ u` contains every nonconstant monomial (`X^{Ns} = X^{Ns-(1,1)} u`), hence is
  maximal (`isMaximal_of_u_mem`).
* For a prime `P ∌ u`, `Q = {t ∈ T | u t ∈ P}` is a prime of `T` with `Q ∩ R = P`
  (`uT ⊆ R`); `Q` is an intersection of maximal ideals of `T`, and contracting gives `P` as an
  intersection of maximal ideals of `R`. -/

namespace R_124.Core

/-- A prime containing `u` contains every nonconstant monomial. -/
theorem mono_mem_of_u_mem {P : Ideal R_124} [hP : P.IsPrime] (hu : u124 ∈ P) {s : CohnMonoid}
    (hs : s ≠ 0) : mono s ∈ P := by
  obtain ⟨ha, hb⟩ := pos_of_ne_zero hs
  set a := (s : ℚ × ℚ).1
  set b := (s : ℚ × ℚ).2
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / a + 1 / b)
  have hNa : 1 < N * a := by
    have : 1 / a < N := by have := one_div_pos.mpr hb; linarith
    rwa [div_lt_iff₀ ha] at this
  have hNb : 1 < N * b := by
    have : 1 / b < N := by have := one_div_pos.mpr ha; linarith
    rwa [div_lt_iff₀ hb] at this
  have hpow : mono s ^ N =
      mono (pt (N * a - 1) (N * b - 1) (by linarith) (by linarith)) * u124 := by
    rw [u124, ← mono_add]
    change (single s 1 : AddMonoidAlgebra (ZMod 2) CohnMonoid) ^ N = single _ 1
    rw [single_pow, one_pow]
    congr 1
    apply Subtype.ext
    ext <;> simp [pt, a, b]
  exact hP.mem_of_pow_mem N (hpow ▸ P.mul_mem_left _ hu)

theorem sub_const_mem {P : Ideal R_124} [P.IsPrime] (hu : u124 ∈ P) (f : R_124) :
    f - const124 (coeff0 f) ∈ P :=
  sub_const_mem_of P (fun _ hs => mono_mem_of_u_mem hu hs) f

/-- A prime containing `u` is maximal. -/
theorem isMaximal_of_u_mem {P : Ideal R_124} [hP : P.IsPrime] (hu : u124 ∈ P) :
    P.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h), fun J x hPJ hxP hxJ => ?_⟩
  have h := sub_const_mem hu x
  have hc : coeff0 x = 1 := by
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (coeff0 x) with h0 | h1
    · exfalso
      apply hxP
      rw [h0, const124, single_zero, sub_zero] at h
      exact h
    · exact h1
  have h1 : const124 1 = 1 := rfl
  rw [hc, h1] at h
  have := J.sub_mem hxJ (hPJ h)
  simpa using this

/-- `Q = {t ∈ T | u t ∈ P}`, for a prime `P ∌ u`. -/
noncomputable def qIdeal (P : Ideal R_124) [hP : P.IsPrime] (hu : u124 ∉ P) : Ideal T124 where
  carrier := {t | rho t ∈ P}
  zero_mem' := by
    change rho 0 ∈ P
    rw [rho_zero]; exact P.zero_mem
  add_mem' := fun {a b} ha hb => by
    change rho (a + b) ∈ P
    rw [rho_add]; exact P.add_mem ha hb
  smul_mem' := fun c t ht => by
    change rho (c * t) ∈ P
    have : rho (c * t) * u124 ∈ P := by rw [rho_mul_u]; exact P.mul_mem_left _ ht
    exact (hP.mem_or_mem this).resolve_right hu

theorem mem_qIdeal {P : Ideal R_124} [P.IsPrime] (hu : u124 ∉ P) {t : T124} :
    t ∈ qIdeal P hu ↔ rho t ∈ P := Iff.rfl

theorem qIdeal_isPrime (P : Ideal R_124) [hP : P.IsPrime] (hu : u124 ∉ P) :
    (qIdeal P hu).IsPrime := by
  refine ⟨fun h => hu ?_, fun {s t} hst => ?_⟩
  · have h1 : (1 : T124) ∈ qIdeal P hu := h ▸ Submodule.mem_top
    rw [mem_qIdeal, ← map_one iota, rho_iota, one_mul] at h1
    exact h1
  · rw [mem_qIdeal] at hst
    have : rho s * rho t ∈ P := by rw [← rho_mul_u]; exact P.mul_mem_right _ hst
    exact hP.mem_or_mem this

theorem comap_qIdeal (P : Ideal R_124) [hP : P.IsPrime] (hu : u124 ∉ P) :
    (qIdeal P hu).comap iota = P := by
  ext r
  rw [Ideal.mem_comap, mem_qIdeal, rho_iota]
  exact ⟨fun h => (hP.mem_or_mem h).resolve_right hu, fun h => P.mul_mem_right _ h⟩

/-- **Maximal ideals of `T` contract to maximal ideals of `R`.** -/
theorem isMaximal_comap_iota (M : Ideal T124) [M.IsMaximal] : (M.comap iota).IsMaximal := by
  set M' := M.comap alpha
  have hM' : M'.IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal alpha alpha_isIntegral M
  let ψ : MvPolynomial (Fin 2) (ZMod 2) ⧸ M' →+* T124 ⧸ M := Ideal.quotientMap M alpha le_rfl
  have hψ : ψ.IsIntegral := alpha_isIntegral.quotient
  let := Ideal.Quotient.field M'
  let := Ideal.Quotient.field M
  have hC : ((Ideal.Quotient.mk M').comp MvPolynomial.C).IsIntegral :=
    MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing _ Ideal.Quotient.mk_surjective
  set φ : ZMod 2 →+* T124 ⧸ M := ψ.comp ((Ideal.Quotient.mk M').comp MvPolynomial.C)
  have hφ : φ.IsIntegral := RingHom.IsIntegral.trans _ _ hC hψ
  set g : R_124 →+* T124 ⧸ M := (Ideal.Quotient.mk M).comp iota
  have hker : RingHom.ker g = M.comap iota := by
    ext r
    simp [g, Ideal.Quotient.eq_zero_iff_mem]
  have hinv : ∀ r : R_124, g r ≠ 0 → ∃ s, g s = (g r)⁻¹ := by
    intro r hr
    let := φ.toAlgebra
    have hint : IsIntegral (ZMod 2) (g r) := hφ (g r)
    have hmem := hint.inv_mem_adjoin
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    let c : ZMod 2 →+* R_124 := algebraMap (ZMod 2) (AddMonoidAlgebra (ZMod 2) CohnMonoid)
    refine ⟨q.eval₂ c r, ?_⟩
    have hq' : Polynomial.aeval (g r) q = (g r)⁻¹ := hq
    rw [Polynomial.hom_eval₂, ← hq', Polynomial.aeval_def, RingHom.algebraMap_toAlgebra]
    congr 1
    exact Subsingleton.elim _ _
  rw [← hker, Ideal.isMaximal_iff]
  refine ⟨fun h => one_ne_zero ((RingHom.mem_ker.mp h).symm.trans (map_one g)).symm,
    fun J x hle hx hxJ => ?_⟩
  have hgx : g x ≠ 0 := fun h => hx (RingHom.mem_ker.mpr h)
  obtain ⟨s, hs⟩ := hinv x hgx
  have h1 : x * s - 1 ∈ J := hle (by
    rw [RingHom.mem_ker, map_sub, map_mul, hs, mul_inv_cancel₀ hgx, map_one, sub_self])
  have := J.sub_mem (J.mul_mem_right s hxJ) h1
  simpa using this

/-- **`F₂[Γ]` is a Jacobson ring.** -/
theorem isJacobsonRing_R_124 : IsJacobsonRing R_124 := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hu : u124 ∈ P
  · have := isMaximal_of_u_mem hu
    exact Ideal.jacobson_eq_self_of_isMaximal
  refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
  by_contra hxP
  have hQ := qIdeal_isPrime P hu
  have hxQ : iota x ∉ qIdeal P hu := by
    rw [← Ideal.mem_comap, comap_qIdeal]; exact hxP
  have hJ : (qIdeal P hu).jacobson = qIdeal P hu :=
    (isJacobsonRing_iff_prime_eq.mp isJacobsonRing_T124) _ hQ
  rw [← hJ, Ideal.jacobson, Submodule.mem_sInf] at hxQ
  push Not at hxQ
  obtain ⟨M, ⟨hQM, hM⟩, hxM⟩ := hxQ
  have hMc := isMaximal_comap_iota M
  have hPM : P ≤ Ideal.comap iota M := by
    intro y hy
    rw [← comap_qIdeal P hu] at hy
    exact hQM hy
  exact hxM ((Ideal.mem_sInf.mp hx) ⟨hPM, hMc⟩)

end R_124.Core

/-- **`RING_000124` is a Jacobson ring** (`PROP_000125`). -/
@[dart_ring_property]
theorem P_125_R_124 : P_125 R_124 := ⟨⟨⟨mul_comm⟩⟩, R_124.Core.isJacobsonRing_R_124⟩

end DartLean
