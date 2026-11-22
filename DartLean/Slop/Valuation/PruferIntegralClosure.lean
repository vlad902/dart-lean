module

public import DartLean.Slop.Excellence.N2Japanese
public import DartLean.Slop.Valuation.Prufer
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

/-!
# Prüfer domains: quotients, integral closures, N-2 localizations

`IsPrufer D` (every finitely generated ideal is projective, the formulation of `P_112`) and its
stability under quotients by primes and integral closure in algebraic extensions, plus
Stacks 032G (localizations of N-2 domains are N-2).
-/

universe u

namespace DartLean

open IsLocalRing

/-- **Prüfer domain** (the repo's formulation, cf. `T_100336`): every finitely generated ideal
is projective. -/
abbrev IsPrufer (D : Type u) [CommRing D] : Prop :=
  ∀ I : Ideal D, I.FG → Module.Projective D I

/-!
## Prüfer and N-2 basics

Existing API: `valuationRing_localization_atPrime`, `projective_of_fg_of_localization_valuationRing`
(`DartLean/Slop/Valuation/Prufer.lean`), Mathlib `Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal`.

Exported:

* `isPrufer_quotient` — `D/𝔭` is Prüfer (its localizations are quotients of valuation rings).
* `isPrufer_integralClosure` — the integral closure of a Prüfer domain in an algebraic extension
  of its fraction field is Prüfer. Proof: `B_𝔪` is a local subring of `L`, integrally closed in `L`,
  and every `w ∈ L` is a root of a polynomial with a unit coefficient (clear denominators over `D`
  and divide by a coefficient generating the content in the valuation ring `D_{𝔪 ∩ D}`); Endler
  (10.11) (`mem_or_inv_mem_of_isUnit_coeff`, via Chevalley and `R = ⋂ V`) then gives
  `x ∈ B_𝔪 ∨ x⁻¹ ∈ B_𝔪`.
* `isIntegrallyClosed_of_isPrufer`.
* `IsN2.localization` — Stacks 032G: localizations of N-2 domains are N-2.
* `isAlgClosed_fractionRing_localization`, `isPrufer_of_valuationRing` — small transfer lemmas.
-/

open IsLocalRing Finset

/-- **Key step of `isPrufer_integralClosure`** (Endler, *Valuation Theory*, (10.11)). Let `R` be a
local subring of a
field `K`, integrally closed in `K`, and let `V` be a valuation subring dominating `R`. If `w ∈ V`
is a root of a polynomial `∑ hⱼ Xʲ` with coefficients in `R`, one of them a unit of `R`, then
`w ∈ R`. With `ℓ` the largest index of a unit coefficient, put `y = ∑_{j ≥ ℓ} hⱼ w^{j-ℓ}` and
`z = ∑_{j < ℓ} hⱼ w^{j+1-ℓ}`; then `w y + z = 0`, `y, z` lie in every valuation ring dominating
`R` (hence in `R`), and `y ≡ h_ℓ` modulo the maximal ideal of `V`, so `y` is a unit of `R`. -/
theorem exists_mem_of_aeval_eq_zero {K : Type*} [Field K] (R : LocalSubring K) [IsIntegrallyClosedIn R.toSubring K]
    (V : ValuationSubring K) (hRV : R ≤ V.toLocalSubring) {w : K} (hw : w ∈ V) (hw0 : w ≠ 0)
    (n : ℕ) (h : ℕ → R.toSubring) (hunit : ∃ j ≤ n, IsUnit (h j))
    (hroot : ∑ j ∈ range (n + 1), (h j : K) * w ^ j = 0) : w ∈ R.toSubring := by
  classical
  obtain ⟨hle, hloc⟩ := hRV
  have hS : ((range (n + 1)).filter (fun j => IsUnit (h j))).Nonempty := by
    obtain ⟨j, hj, hu⟩ := hunit
    exact ⟨j, by simp [Nat.lt_succ_of_le hj, hu]⟩
  set ℓ := ((range (n + 1)).filter (fun j => IsUnit (h j))).max' hS with hℓ
  have hℓmem : ℓ ∈ (range (n + 1)).filter (fun j => IsUnit (h j)) := max'_mem _ _
  have hℓn : ℓ < n + 1 := by simpa using (mem_filter.mp hℓmem).1
  have hℓu : IsUnit (h ℓ) := (mem_filter.mp hℓmem).2
  have hgt : ∀ j, ℓ < j → j < n + 1 → ¬ IsUnit (h j) := by
    intro j hj hjn hu
    have : j ≤ ℓ := le_max' _ _ (by simp [hjn, hu])
    omega
  -- elements of `V`
  let ιV : R.toSubring →+* V := Subring.inclusion hle
  have hιV : ∀ a : R.toSubring, ((ιV a : V) : K) = (a : K) := fun a => rfl
  set y : K := ∑ j ∈ Ico ℓ (n + 1), (h j : K) * w ^ (j - ℓ) with hy
  set z : K := ∑ j ∈ range ℓ, (h j : K) * w⁻¹ ^ (ℓ - 1 - j) with hz
  have hrel : w * y + z = 0 := by
    have hA : w ^ ℓ * (w * y) = w * ∑ j ∈ Ico ℓ (n + 1), (h j : K) * w ^ j := by
      rw [hy, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjℓ : ℓ ≤ j := (mem_Ico.mp hj).1
      calc w ^ ℓ * (w * ((h j : K) * w ^ (j - ℓ)))
          = w * (h j : K) * (w ^ ℓ * w ^ (j - ℓ)) := by ring
        _ = w * ((h j : K) * w ^ j) := by rw [← pow_add, Nat.add_sub_cancel' hjℓ]; ring
    have hB : w ^ ℓ * z = w * ∑ j ∈ range ℓ, (h j : K) * w ^ j := by
      rw [hz, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjℓ : j < ℓ := mem_range.mp hj
      have : w ^ ℓ * w⁻¹ ^ (ℓ - 1 - j) = w ^ (j + 1) := by
        have hk : ℓ - 1 - j + (j + 1) = ℓ := by omega
        calc w ^ ℓ * w⁻¹ ^ (ℓ - 1 - j)
            = w ^ (ℓ - 1 - j + (j + 1)) * w⁻¹ ^ (ℓ - 1 - j) := by rw [hk]
          _ = (w * w⁻¹) ^ (ℓ - 1 - j) * w ^ (j + 1) := by rw [pow_add, mul_pow]; ring
          _ = w ^ (j + 1) := by rw [mul_inv_cancel₀ hw0]; simp
      calc w ^ ℓ * ((h j : K) * w⁻¹ ^ (ℓ - 1 - j))
          = (h j : K) * (w ^ ℓ * w⁻¹ ^ (ℓ - 1 - j)) := by ring
        _ = w * ((h j : K) * w ^ j) := by rw [this]; ring
    have h1 : w ^ ℓ * (w * y + z) = w * ∑ j ∈ range (n + 1), (h j : K) * w ^ j := by
      rw [← Finset.sum_range_add_sum_Ico _ hℓn.le]
      linear_combination hA + hB
    rw [hroot, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hw0)
  have hyz : ∀ W : ValuationSubring K, R ≤ W.toLocalSubring → y ∈ W ∧ z ∈ W := by
    intro W hW
    have hRW : ∀ a : R.toSubring, (a : K) ∈ W := fun a => hW.1 a.property
    rcases W.mem_or_inv_mem w with hwW | hwW
    · have hyW : y ∈ W := by
        rw [hy]
        exact W.toSubring.sum_mem fun j _ =>
          W.toSubring.mul_mem (hRW _) (W.toSubring.pow_mem hwW _)
      refine ⟨hyW, ?_⟩
      rw [eq_neg_of_add_eq_zero_right hrel]
      exact W.toSubring.neg_mem (W.toSubring.mul_mem hwW hyW)
    · have hzW : z ∈ W := by
        rw [hz]
        exact W.toSubring.sum_mem fun j _ =>
          W.toSubring.mul_mem (hRW _) (W.toSubring.pow_mem hwW _)
      refine ⟨?_, hzW⟩
      have : y = -(w⁻¹ * z) := by
        have e : z = -(w * y) := eq_neg_of_add_eq_zero_right hrel |>.trans rfl
        rw [e]; field_simp
      rw [this]
      exact W.toSubring.neg_mem (W.toSubring.mul_mem hwW hzW)
  have hiInf := LocalSubring.eq_iInf_of_isIntegrallyClosedIn (R := R)
  have memR : ∀ t : K, (∀ W : ValuationSubring K, R ≤ W.toLocalSubring → t ∈ W) →
      t ∈ R.toSubring := fun t ht => by
    rw [hiInf]; exact Subring.mem_iInf.mpr (fun W => ht W.val W.property)
  have hyR : y ∈ R.toSubring := memR y fun W hW => (hyz W hW).1
  have hzR : z ∈ R.toSubring := memR z fun W hW => (hyz W hW).2
  -- `y` is a unit of `R`
  have hyu : IsUnit (⟨y, hyR⟩ : R.toSubring) := by
    by_contra hnu
    have hnuV : ¬ IsUnit (ιV ⟨y, hyR⟩) := fun hu => hnu (hloc.map_nonunit _ hu)
    have hyeq : ιV ⟨y, hyR⟩ = ιV (h ℓ) + ∑ j ∈ Ico (ℓ + 1) (n + 1), ιV (h j) * (⟨w, hw⟩ : V) ^ (j - ℓ) := by
      apply Subtype.ext
      have e : y = (h ℓ : K) + ∑ j ∈ Ico (ℓ + 1) (n + 1), (h j : K) * w ^ (j - ℓ) := by
        rw [hy, Finset.sum_eq_sum_Ico_succ_bot (by omega)]; simp
      change y = _
      rw [e]
      push_cast
      rfl
    have hmem : ∑ j ∈ Ico (ℓ + 1) (n + 1), ιV (h j) * (⟨w, hw⟩ : V) ^ (j - ℓ) ∈ maximalIdeal V := by
      refine Ideal.sum_mem _ fun j hj => ?_
      have hj' := mem_Ico.mp hj
      refine Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).mpr fun hu => ?_)
      exact hgt j (by omega) hj'.2 (hloc.map_nonunit _ hu)
    have h1 : ιV (h ℓ) ∈ maximalIdeal V := by
      have : ιV (h ℓ) = ιV ⟨y, hyR⟩ - ∑ j ∈ Ico (ℓ + 1) (n + 1), ιV (h j) * (⟨w, hw⟩ : V) ^ (j - ℓ) := by
        rw [hyeq]; ring
      rw [this]
      exact Ideal.sub_mem _ ((mem_maximalIdeal _).mpr hnuV) hmem
    exact (mem_maximalIdeal _).mp h1 (hℓu.map ιV)
  obtain ⟨c, hc⟩ := hyu.exists_right_inv
  have hc' : y * (c : K) = 1 := by simpa using congrArg (fun t : R.toSubring => (t : K)) hc
  have : w = -z * (c : K) := by
    calc w = w * (y * (c : K)) := by rw [hc', mul_one]
      _ = (w * y) * (c : K) := by ring
      _ = -z * (c : K) := by rw [eq_neg_of_add_eq_zero_left hrel]
  rw [this]
  exact R.toSubring.mul_mem (R.toSubring.neg_mem hzR) c.property

/-- A local subring `R` of a field `K`, integrally closed in `K`, such that every nonzero `w` is a
root of a polynomial over `R` with a unit coefficient, satisfies `x ∈ R ∨ x⁻¹ ∈ R` for all `x`
(Endler (10.11)). -/
theorem mem_or_inv_mem_of_isUnit_coeff {K : Type*} [Field K] (R : LocalSubring K) [IsIntegrallyClosedIn R.toSubring K]
    (hpoly : ∀ w : K, w ≠ 0 → ∃ (n : ℕ) (h : ℕ → R.toSubring),
      (∃ j ≤ n, IsUnit (h j)) ∧ ∑ j ∈ range (n + 1), (h j : K) * w ^ j = 0)
    (x : K) : x ∈ R.toSubring ∨ x⁻¹ ∈ R.toSubring := by
  by_cases hx : x ∈ R.toSubring
  · exact Or.inl hx
  right
  obtain ⟨V, hRV, hxV⟩ := R.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ R.toSubring.zero_mem)
  have hxi : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hxV
  obtain ⟨n, h, hu, hr⟩ := hpoly x⁻¹ (inv_ne_zero hx0)
  exact exists_mem_of_aeval_eq_zero R V hRV hxi (inv_ne_zero hx0) n h hu hr

/-- A local subring of a field with `x ∈ R ∨ x⁻¹ ∈ R` for all `x` is a valuation ring. -/
theorem valuationRing_of_mem_or_inv_mem {K : Type*} [Field K] (R : LocalSubring K)
    (H : ∀ x : K, x ∈ R.toSubring ∨ x⁻¹ ∈ R.toSubring) : ValuationRing R.toSubring := by
  have : PreValuationRing R.toSubring := ⟨fun a b => by
    rcases eq_or_ne (a : K) 0 with ha | ha
    · exact ⟨0, Or.inr (by apply Subtype.ext; simp [ha])⟩
    rcases H ((b : K) / (a : K)) with h | h
    · refine ⟨⟨_, h⟩, Or.inl (Subtype.ext ?_)⟩
      simp [mul_div_cancel₀ _ ha]
    · rcases eq_or_ne (b : K) 0 with hb | hb
      · exact ⟨0, Or.inl (by apply Subtype.ext; simp [hb])⟩
      refine ⟨⟨_, h⟩, Or.inr (Subtype.ext ?_)⟩
      simp only [Subring.coe_mul, inv_div]
      field_simp⟩
  exact .mk

/-- Quotients of Prüfer domains by primes are Prüfer. -/
theorem isPrufer_quotient {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D)
    (𝔭 : Ideal D) [𝔭.IsPrime] : IsPrufer (D ⧸ 𝔭) := by
  intro I hI
  refine projective_of_fg_of_localization_valuationRing (R := D ⧸ 𝔭) (fun 𝔫 h𝔫 => ?_) I hI
  have hm : (𝔫.comap (Ideal.Quotient.mk 𝔭)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have := h𝔫.isPrime
  have := hm.isPrime
  have hV := valuationRing_localization_atPrime hpr (𝔫.comap (Ideal.Quotient.mk 𝔭))
  have hdom : IsDomain (Localization.AtPrime 𝔫) :=
    IsLocalization.isDomain_localization 𝔫.primeCompl_le_nonZeroDivisors
  refine Function.Surjective.valuationRing (Localization.localRingHom
    (𝔫.comap (Ideal.Quotient.mk 𝔭)) 𝔫 (Ideal.Quotient.mk 𝔭) rfl) ?_
  intro y
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔫.primeCompl y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (s : D ⧸ 𝔭)
  have hts : t ∈ (𝔫.comap (Ideal.Quotient.mk 𝔭)).primeCompl := by
    intro h; apply s.property; rw [← ht]; exact h
  refine ⟨IsLocalization.mk' _ a ⟨t, hts⟩, ?_⟩
  rw [Localization.localRingHom_mk']
  congr

/-- The integral closure of a Prüfer domain in an algebraic extension of its fraction
field is a Prüfer domain. -/
theorem isPrufer_integralClosure {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D)
    (L : Type u) [Field L] [Algebra D L] [Algebra (FractionRing D) L]
    [IsScalarTower D (FractionRing D) L] [Algebra.IsAlgebraic (FractionRing D) L]
    (hinj : Function.Injective (algebraMap D L)) :
    IsPrufer (integralClosure D L) := by
  intro I hI
  refine projective_of_fg_of_localization_valuationRing (R := integralClosure D L)
    (fun m hm => ?_) I hI
  have hmp : m.IsPrime := hm.isPrime
  let B' : Subring L := (integralClosure D L).toSubring
  let m' : Ideal B' := m
  have hm'p : m'.IsPrime := hmp
  let R := LocalSubring.ofPrime B' m'
  have hint : IsIntegrallyClosedIn R.toSubring L := by
    rw [Subring.isIntegrallyClosedIn_iff]
    intro x hx
    obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (M := m'.primeCompl) (Rₘ := R.toSubring) x hx
    have hsx : s • x ∈ B' := Subring.isIntegrallyClosedIn_iff.mp
      (inferInstance : IsIntegrallyClosedIn B' L) hs
    obtain ⟨u, hu⟩ := (IsLocalization.map_units R.toSubring s).exists_right_inv
    have hu' : ((s : B') : L) * (u : L) = 1 := by
      have := congrArg (fun t : R.toSubring => (t : L)) hu
      exact this
    have hsx' : s • x = ((s : B') : L) * x := by
      rw [Submonoid.smul_def, Subring.smul_def, smul_eq_mul]
    have : x = (s • x) * (u : L) := by
      rw [hsx']; calc x = x * (((s : B') : L) * (u : L)) := by rw [hu', mul_one]
        _ = _ := by ring
    rw [this]
    exact R.toSubring.mul_mem (LocalSubring.le_ofPrime B' m' hsx) u.property
  have hpoly : ∀ w : L, w ≠ 0 → ∃ (n : ℕ) (h : ℕ → R.toSubring),
      (∃ j ≤ n, IsUnit (h j)) ∧ ∑ j ∈ range (n + 1), (h j : L) * w ^ j = 0 := by
    intro w hw0
    let φ : D →+* B' := algebraMap D (integralClosure D L)
    let p : Ideal D := m.comap (algebraMap D (integralClosure D L))
    have hp : p.IsPrime := Ideal.comap_isPrime _ _
    have hVal : ValuationRing (Localization.AtPrime p) := valuationRing_localization_atPrime hpr p
    have hVdom : IsDomain (Localization.AtPrime p) :=
      IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
    let ι : Localization.AtPrime p →+* R.toSubring := IsLocalization.lift (M := p.primeCompl)
      (g := (algebraMap B' R.toSubring).comp φ) (fun y => by
        have hy : φ y ∈ m'.primeCompl := y.property
        exact IsLocalization.map_units R.toSubring (⟨φ y, hy⟩ : m'.primeCompl))
    have hι : ∀ c : D, ((ι (algebraMap D _ c) : R.toSubring) : L) = algebraMap D L c := fun c => by
      rw [IsLocalization.lift_eq]; rfl
    have halg : IsAlgebraic D w :=
      (IsFractionRing.isAlgebraic_iff D (FractionRing D) L).mpr (Algebra.IsAlgebraic.isAlgebraic w)
    obtain ⟨q, hq0, hq⟩ := halg
    have hsne : q.support.Nonempty := by
      rw [Polynomial.support_nonempty]; exact hq0
    obtain ⟨k, hk, hdvd⟩ := exists_dvd_forall_of_valuationRing (A := Localization.AtPrime p)
      q.support (fun i => algebraMap D _ (q.coeff i)) hsne
    classical
    have ht : ∀ j, ∃ t : Localization.AtPrime p,
        algebraMap D _ (q.coeff j) = algebraMap D _ (q.coeff k) * t := by
      intro j
      by_cases hj : j ∈ q.support
      · obtain ⟨t, ht⟩ := hdvd j hj
        exact ⟨t, ht⟩
      · refine ⟨0, ?_⟩
        rw [Polynomial.notMem_support_iff.mp hj]; simp
    choose t ht using ht
    have hk0 : algebraMap D L (q.coeff k) ≠ 0 := by
      intro h0
      exact (Polynomial.mem_support_iff.mp hk) (hinj (h0.trans (map_zero _).symm))
    have hmul : ∀ j, algebraMap D L (q.coeff j) = algebraMap D L (q.coeff k) * (ι (t j) : L) := by
      intro j
      rw [← hι, ← hι, ← Subring.coe_mul, ← map_mul, ← ht j]
    refine ⟨q.natDegree, fun j => ι (t j), ⟨k, Polynomial.le_natDegree_of_mem_supp k hk, ?_⟩, ?_⟩
    · have h1 : ((ι (t k) : R.toSubring) : L) = 1 := by
        have := hmul k
        have h2 : algebraMap D L (q.coeff k) * ((ι (t k) : R.toSubring) : L)
            = algebraMap D L (q.coeff k) * 1 := by rw [mul_one, ← this]
        exact mul_left_cancel₀ hk0 h2
      have : ι (t k) = 1 := Subtype.ext h1
      change IsUnit (ι (t k))
      rw [this]; exact isUnit_one
    · apply mul_left_cancel₀ hk0
      rw [mul_zero, Finset.mul_sum, ← hq, Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, hmul j]; ring
  have hval : ValuationRing R.toSubring := valuationRing_of_mem_or_inv_mem R (mem_or_inv_mem_of_isUnit_coeff R hpoly)
  have hdom : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  exact Function.Surjective.valuationRing (LocalSubring.ofPrimeEquiv B' m').symm.toRingEquiv.toRingHom
    (LocalSubring.ofPrimeEquiv B' m').symm.surjective

/-- Prüfer domains are integrally closed. -/
theorem isIntegrallyClosed_of_isPrufer {D : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) : IsIntegrallyClosed D := by
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hpm => ?_
  have := hpm.isPrime
  have hdom : IsDomain (Localization.AtPrime p) :=
    IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  have := valuationRing_localization_atPrime hpr p
  exact (ValuationRing.integers (Localization.AtPrime p)
    (FractionRing (Localization.AtPrime p))).isIntegrallyClosed

/-- **Stacks 032G.** A localization of an N-2 domain is N-2. -/
@[stacks 032G]
theorem IsN2.localization {R : Type u} [CommRing R] [IsDomain R] (h : IsN2 R) (S : Submonoid R)
    (hS : S ≤ nonZeroDivisors R) : IsN2 (Localization S) := by
  intro K _ _ _ L _ _ _ _ hfin
  let _ : Algebra R K := ((algebraMap (Localization S) K).comp (algebraMap R (Localization S))).toAlgebra
  have : IsScalarTower R (Localization S) K := .of_algebraMap_eq (fun _ => rfl)
  have : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
  have hinjS : Function.Injective (algebraMap R (Localization S)) := IsLocalization.injective _ hS
  have : IsFractionRing R K := by
    have h1 := IsLocalization.localization_localization_isLocalization_of_has_all_units S
      (nonZeroDivisors (Localization S)) K (fun x hx => hx.mem_nonZeroDivisors)
    have h2 : (nonZeroDivisors (Localization S)).comap (algebraMap R (Localization S)) = nonZeroDivisors R := by
      ext x
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      exact (map_ne_zero_iff _ hinjS)
    rw [h2] at h1
    exact h1
  let _ : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R (Localization S) L := .of_algebraMap_eq (fun x => by
    simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply (Localization S) K L])
  have hB := h K L hfin
  have hinj : Function.Injective (algebraMap R L) :=
    (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have : IsLocalization (Algebra.algebraMapSubmonoid L S) L := by
    refine IsLocalization.of_le_isUnit (S := Algebra.algebraMapSubmonoid L S) ?_
    rintro _ ⟨s, hs, rfl⟩
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have : s = 0 := hinj (h0.trans (map_zero _).symm)
    exact nonZeroDivisors.coe_ne_zero ⟨s, hS hs⟩ this
  let _ : Algebra (integralClosure R L) (integralClosure (Localization S) L) :=
    ((algebraMap (integralClosure R L) L).codRestrict
      (integralClosure (Localization S) L).toSubring (fun x => by
        have : IsIntegral (Localization S) (x : L) := x.property.tower_top (R := R)
        exact this)).toAlgebra
  have : IsScalarTower (integralClosure R L) (integralClosure (Localization S) L) L :=
    .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R (integralClosure R L) (integralClosure (Localization S) L) :=
    .of_algebraMap_eq (fun x => Subtype.ext rfl)
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R L) S)
      (integralClosure (Localization S) L) := by
    apply IsLocalization.integralClosure (S := L) (Rf := Localization S) (Sf := L)
  exact Module.Finite.of_isLocalization R (integralClosure R L) S

/-- Localizations of a domain with algebraically closed fraction field have algebraically
closed fraction field. -/
theorem isAlgClosed_fractionRing_localization {D : Type u} [CommRing D] [IsDomain D]
    [IsAlgClosed (FractionRing D)] (S : Submonoid D) (hS : S ≤ nonZeroDivisors D)
    [IsDomain (Localization S)] : IsAlgClosed (FractionRing (Localization S)) := by
  let f : Localization S →+* FractionRing D := IsLocalization.lift (M := S)
    (g := algebraMap D (FractionRing D)) (fun s => IsLocalization.map_units _ ⟨s.val, hS s.property⟩)
  let _ : Algebra (Localization S) (FractionRing D) := f.toAlgebra
  have : IsScalarTower D (Localization S) (FractionRing D) :=
    .of_algebraMap_eq (fun x => (IsLocalization.lift_eq (M := S) _ x).symm)
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S (Localization S) (FractionRing D)
  exact IsAlgClosed.of_ringEquiv (FractionRing D) _
    (IsLocalization.algEquiv (nonZeroDivisors (Localization S)) (FractionRing D) (FractionRing (Localization S))).toRingEquiv

/-- Valuation rings are Prüfer (finitely generated ideals are principal, hence free). -/
theorem isPrufer_of_valuationRing (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] :
    IsPrufer V := by
  intro I hI
  rcases eq_or_ne I ⊥ with rfl | h0
  · infer_instance
  have : I.IsPrincipal := IsBezout.isPrincipal_of_FG I hI
  have : Module.Free V I := Module.Free.of_equiv (Ideal.isoBaseOfIsPrincipal h0)
  infer_instance

end DartLean
