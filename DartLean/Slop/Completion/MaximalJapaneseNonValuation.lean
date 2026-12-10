module

public import DartLean.Slop.Completion.MaximalRingLemmaX
public import DartLean.Slop.Completion.MaximalRingChart
public import DartLean.Slop.Excellence.N2Japanese
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import DartLean.Slop.RingTheorems.T_101197.QuasiPruferUC
public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.RingProperties.P_171.Def
public import DartLean.RingProperties.P_64.Def

@[expose] public section

universe u

namespace DartLean

/-! # The normalization of a non-Noetherian N-2 maximal domain is a valuation ring

This is the non-valuation branch of `T_101935` (an N-2 maximal ring is universally Japanese),
together with the assembly of its non-Noetherian case.

* `MaximalJapanese.isIntegral_of_trace_stable` (*trace projection*): let `U ⊆ B ⊆ K = Frac U`,
  `L / K` of degree `n` with `n ∈ Bˣ`, and the integral closure `C` of `U` in `L` finite over `U`.
  If `B · (C ∩ ker Tr) ⊆ C` (and `C ∩ ker Tr ≠ 0`), then `B` is integral over `U`:
  `M = {n c - Tr c : c ∈ C}` is finitely generated, nonzero and `B`-stable.
* `MaximalJapanese.isIntegral_of_kummer` (*Kummer obstruction*): if `U` is N-2 and integrally
  closed, `B ⊆ K` is an integrally closed local overring with `𝔪_B ⊆ U`, and some
  `f ∈ 𝔪_B ∖ 𝔪_B²`, then `B` is integral over `U`.  Use `L = K(f^{1/p})` with `p ∈ {2, 3}` a unit
  of `B`; `stable_two`, `stable_three` check the stability hypothesis by explicit computation.
* `MaximalJapanese.badIdeal`: in an integrally closed linearly compact local domain, the elements
  `x` with `x = 0` or `⋂ₙ xⁿU = 0` form a divided prime `Q` (the other elements are comparable
  with everything).
* `MaximalJapanese.valuationRing_of_isN2`: an N-2 integrally closed linearly compact local domain
  that is not Noetherian is a valuation ring.  If `Q` is the maximal ideal,
  `valuationRing_or_isNoetherianRing_of_powInf` applies to `U`; if `Q = 0`, `U` is a valuation
  ring; otherwise it applies to `U_Q` (linearly compact since `c U_Q ⊆ U` for `0 ≠ c ∈ Q`),
  and a Noetherian `U_Q` is excluded by the Kummer obstruction.
* `MaximalJapanese.valuationRing_integralClosure`: the normalization of a non-Noetherian N-2
  linearly compact domain is a valuation ring.
* `T_101935_not_isNoetherianRing_of_valuation`: the non-Noetherian case of `T_101935`, given the
  valuation branch as a hypothesis.

The argument avoids complete integral closure, root division and the homogeneous independence
lemma: instead of proving that the normalization is completely integrally closed, it localizes at
the divided prime of "non-Archimedean" elements, where
`valuationRing_or_isNoetherianRing_of_powInf` applies directly, and the only use of N-2 is a
single Kummer extension `K(f^{1/p})` with `f ∈ 𝔪 ∖ 𝔪²` of the Noetherian localization
(the obstruction is a pure-component argument, with the projection given by the trace).  Linear
compactness background: D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. 75
(1953) 79–90.
-/

namespace MaximalJapanese

open Polynomial IsLocalRing IntermediateField

/-! ### The trace projection -/

section Projection

variable {U K L : Type*} [CommRing U] [Field K] [Algebra U K] [Field L] [Algebra K L] [Algebra U L]
  [IsScalarTower U K L]
  [FiniteDimensional K L]

/-- **Trace projection.**  Let `B ⊇ U` be an overring inside `K`, `L / K` finite of degree `n`
with `n` a unit of `B`, and suppose the integral closure `C` of `U` in `L` is a finite
`U`-module.  If `B · (C ∩ ker Tr) ⊆ C` and `C ∩ ker Tr ≠ 0`, then `B` is integral over `U`:
`M = {n c - Tr c : c ∈ C}` is a nonzero finitely generated `U`-module with `B M ⊆ M`. -/
theorem isIntegral_of_trace_stable (B : Subalgebra U K) (n : ℕ)
    (hn : Module.finrank K L = n) (hnB : IsUnit (n : B))
    (hfin : Module.Finite U (integralClosure U L))
    (hJ : ∀ x : L, IsIntegral U x → Algebra.trace K L x = 0 →
      ∀ b : B, IsIntegral U (algebraMap K L b * x))
    {x₀ : L} (hx₀ : x₀ ≠ 0) (hx₀i : IsIntegral U x₀) (hx₀t : Algebra.trace K L x₀ = 0)
    (b : B) : IsIntegral U (b : K) := by
  have hnK : (n : K) ≠ 0 := by
    intro h
    have : ((n : B) : K) = 0 := by simpa using h
    exact hnB.ne_zero (Subtype.ext this)
  let φ : L →ₗ[U] L := n • LinearMap.id -
    ((Algebra.linearMap K L).comp (Algebra.trace K L)).restrictScalars U
  have hφ : ∀ x, φ x = (n : L) * x - algebraMap K L (Algebra.trace K L x) := by
    intro x; simp [φ, nsmul_eq_mul]
  have htrφ : ∀ x, Algebra.trace K L (φ x) = 0 := by
    intro x
    rw [hφ, map_sub, Algebra.trace_algebraMap, hn]
    have : ((n : L)) = algebraMap K L (n : K) := by simp
    rw [this, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, nsmul_eq_mul, sub_self]
  have hintφ : ∀ x, IsIntegral U x → IsIntegral U (φ x) := by
    intro x hx
    rw [hφ]
    refine (IsIntegral.mul ?_ hx).sub ?_
    · have : (n : L) = algebraMap U L (n : U) := by simp
      rw [this]; exact isIntegral_algebraMap
    · exact (Algebra.isIntegral_trace hx).algebraMap
  have htr_smul : ∀ (k : K) (x : L),
      Algebra.trace K L (algebraMap K L k * x) = k * Algebra.trace K L x := by
    intro k x; rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  let C := integralClosure U L
  let M : Submodule U L := (Subalgebra.toSubmodule C).map φ
  have hMfg : M.FG := Submodule.FG.map _ (Module.Finite.iff_fg.mp hfin)
  have hM0 : M ≠ ⊥ := by
    intro h
    have hmem : φ x₀ ∈ M := Submodule.mem_map_of_mem (p := Subalgebra.toSubmodule C) hx₀i
    rw [h, Submodule.mem_bot, hφ, hx₀t, map_zero, sub_zero] at hmem
    have : (n : L) ≠ 0 := by
      have : (n : L) = algebraMap K L (n : K) := by simp
      rw [this]; exact (_root_.map_ne_zero _).mpr hnK
    exact mul_ne_zero this hx₀ hmem
  refine isIntegral_of_smul_mem_submodule (A := K) M hM0 hMfg (b : K) ?_
  rintro _ ⟨c, hc, rfl⟩
  have hc' : IsIntegral U c := hc
  set b' : B := b * ↑hnB.unit⁻¹
  have hm := hintφ c hc'
  have hx := hJ (φ c) hm (htrφ c) b'
  refine ⟨algebraMap K L b' * φ c, hx, ?_⟩
  have hb' : (b' : K) * (n : K) = b := by
    have : b' * (n : B) = b := by simp [b', mul_assoc]
    simpa using congrArg (fun z : B => (z : K)) this
  change φ (algebraMap K L b' * φ c) = (b : K) • φ c
  rw [hφ, htr_smul, htrφ, mul_zero, map_zero, sub_zero, Algebra.smul_def, ← hb', map_mul,
    map_natCast]
  ring

end Projection


/-! ### Kummer extensions of degree two and three -/

section Kummer

variable {U K : Type u} [CommRing U] [Field K] [Algebra U K] [IsFractionRing U K]
  (B : Subalgebra U K) [IsIntegrallyClosed B]

include B in
/-- `B` is integrally closed in `K`. -/
theorem mem_of_isIntegral {y : K} (h : IsIntegral B y) : y ∈ B := by
  obtain ⟨z, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := B) (K := K)).mp h
  exact z.property

include B in
theorem mem_of_pow_mem {y : K} {k : ℕ} (hk : 0 < k) (h : y ^ k ∈ B) : y ∈ B :=
  mem_of_isIntegral B (IsIntegral.of_pow hk
    (isIntegral_algebraMap (R := B) (A := K) (x := (⟨y ^ k, h⟩ : B))))

/-- If `f ∈ 𝔪 ∖ 𝔪²` then `f` is not a unit times a `k`-th power (`k ≥ 2`). -/
theorem false_of_eq_unit_mul_pow [IsLocalRing B] {f : B} (hfm : f ∈ maximalIdeal B)
    (hf2 : f ∉ maximalIdeal B ^ 2) {y : K} {k : ℕ} (hk : 2 ≤ k) {v : B} (hv : IsUnit v)
    (h : (f : K) = v * y ^ k) : False := by
  have hyk : y ^ k ∈ B := by
    have : y ^ k = ((↑hv.unit⁻¹ * f : B) : K) := by
      rw [Subalgebra.coe_mul, h, ← mul_assoc, ← Subalgebra.coe_mul]; simp
    rw [this]; exact Subtype.property _
  have hy := mem_of_pow_mem B (by omega) hyk
  set y' : B := ⟨y, hy⟩
  have hf : f = v * y' ^ k := Subtype.ext (by simp [h, y'])
  have hym : y' ∈ maximalIdeal B := by
    by_contra hy'
    exact (mem_maximalIdeal _).mp hfm
      (hf ▸ hv.mul ((IsLocalRing.notMem_maximalIdeal.mp hy').pow k))
  apply hf2
  rw [hf, show k = 2 + (k - 2) by omega, pow_add]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hym 2))

theorem nextCoeff_X_pow_sub_C' {n : ℕ} (hn : 2 ≤ n) (a : K) : (X ^ n - C a).nextCoeff = 0 := by
  rw [nextCoeff_of_natDegree_pos (by rw [natDegree_X_pow_sub_C]; omega), natDegree_X_pow_sub_C,
    coeff_sub, coeff_X_pow, coeff_C]
  simp only [show n - 1 ≠ n by omega, show n - 1 ≠ 0 by omega, ite_false, sub_zero]

/-- The trace of an element with minimal polynomial `Xⁿ - a`, `n ≥ 2`, is zero. -/
theorem trace_eq_zero_of_minpoly {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    {y : L} {n : ℕ} (hn : 2 ≤ n) {a : K} (h : minpoly K y = X ^ n - C a) :
    Algebra.trace K L y = 0 := by
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, h, nextCoeff_X_pow_sub_C' hn, neg_zero, mul_zero]

/-- In an extension of degree `3`, a monic cubic killing `y ∉ K` is its minimal polynomial. -/
theorem minpoly_eq_of_finrank_three {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    (h3 : Module.finrank K L = 3) {y : L} (hy : y ∉ (algebraMap K L).range) {P : K[X]}
    (hP : P.Monic) (hPdeg : P.natDegree = 3) (hPy : aeval y P = 0) : minpoly K y = P := by
  have hint : IsIntegral K y := .of_finite K y
  have hdvd : (minpoly K y).natDegree ∣ 3 := by
    rw [← IntermediateField.adjoin.finrank hint, ← h3]
    exact ⟨_, (Module.finrank_mul_finrank K K⟮y⟯ L).symm⟩
  have hne : (minpoly K y).natDegree ≠ 1 := fun h => hy (minpoly.natDegree_eq_one_iff.mp h)
  have hdeg : (minpoly K y).natDegree = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left hne
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP (minpoly.dvd K y hPy)
    (by omega)).symm

omit [IsIntegrallyClosed B] [IsFractionRing U K] in
/-- An element of `L` whose power is the image of an element of `𝔪` is integral over `U`. -/
theorem isIntegral_of_pow_eq [IsLocalRing B]
    (hmU : ∀ y ∈ maximalIdeal B, ∃ r : U, algebraMap U K r = y)
    {L : Type*} [CommRing L] [Algebra K L] [Algebra U L] [IsScalarTower U K L]
    {x : L} {k : ℕ} (hk : 0 < k) {z : B} (hz : z ∈ maximalIdeal B)
    (h : x ^ k = algebraMap K L z) : IsIntegral U x := by
  obtain ⟨r, hr⟩ := hmU z hz
  refine IsIntegral.of_pow hk ?_
  rw [h, ← hr, ← IsScalarTower.algebraMap_apply]
  exact isIntegral_algebraMap

/-- An element of `K` whose image in `L` is integral over `U` lies in `U`. -/
theorem exists_of_isIntegral_algebraMap' {U K L : Type*} [CommRing U] [IsDomain U]
    [IsIntegrallyClosed U] [Field K] [Algebra U K] [IsFractionRing U K] [Field L] [Algebra K L]
    [Algebra U L] [IsScalarTower U K L] {y : K} (h : IsIntegral U (algebraMap K L y)) :
    ∃ r : U, algebraMap U K r = y :=
  IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp h)

theorem trace_algebraMap_mul {K L : Type*} [Field K] [Field L] [Algebra K L] (k : K) (x : L) :
    Algebra.trace K L (algebraMap K L k * x) = k * Algebra.trace K L x := by
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

theorem isIntegral_of_cubic {R A : Type*} [CommRing R] [Nontrivial R] [Ring A] [Algebra R A]
    (s t : R) {y : A} (h : y ^ 3 = algebraMap R A s * y + algebraMap R A t) : IsIntegral R y := by
  refine ⟨X ^ 3 - C s * X - C t, by monicity!, ?_⟩
  rw [← aeval_def]; simp [h]

theorem isIntegral_of_quadratic {R A : Type*} [CommRing R] [Nontrivial R] [Ring A] [Algebra R A]
    (s t : R) {y : A} (h : y ^ 2 = algebraMap R A s * y - algebraMap R A t) :
    IsIntegral R y := by
  refine ⟨X ^ 2 - C s * X + C t, by monicity!, ?_⟩
  rw [← aeval_def]; simp [h]

section Stable

variable [IsDomain U] [IsIntegrallyClosed U] [IsLocalRing B]
  (hmU : ∀ y ∈ maximalIdeal B, ∃ r : U, algebraMap U K r = y)
  {f : B} (hfm : f ∈ maximalIdeal B) (hf2 : f ∉ maximalIdeal B ^ 2)
  {L : Type*} [Field L] [Algebra K L] [Algebra U L] [IsScalarTower U K L] [FiniteDimensional K L]

include hmU hfm hf2 in
/-- **Stability, degree two.**  If `2` is a unit of `B` and `L = K(α)`, `α² = f`, then for every
`U`-integral `x ∈ L` of trace zero and every `b ∈ B`, `b x` is `U`-integral. -/
theorem stable_two (hfr : Module.finrank K L = 2) (h2 : IsUnit (2 : B)) {α : L}
    (hα : α ^ 2 = algebraMap K L f) (htrα : Algebra.trace K L α = 0)
    (hdec : ∀ x : L, ∃ c₀ c₁ : K, x = algebraMap K L c₀ + algebraMap K L c₁ * α)
    (x : L) (hx : IsIntegral U x) (htr : Algebra.trace K L x = 0) (b : B) :
    IsIntegral U (algebraMap K L b * x) := by
  have h2K : (2 : K) ≠ 0 := by
    intro h
    exact h2.ne_zero (Subtype.ext ((map_ofNat B.val 2).trans h))
  obtain ⟨c₀, c₁, rfl⟩ := hdec x
  rw [map_add, Algebra.trace_algebraMap, trace_algebraMap_mul, htrα, hfr, mul_zero,
    add_zero, nsmul_eq_mul] at htr
  have hc₀ : c₀ = 0 := by
    rcases mul_eq_zero.mp htr with h | h
    · exact absurd (by exact_mod_cast h) h2K
    · exact h
  subst hc₀
  rw [map_zero, zero_add] at hx ⊢
  have hsq : (algebraMap K L c₁ * α) ^ 2 = algebraMap K L (c₁ ^ 2 * f) := by
    rw [mul_pow, hα, map_mul, map_pow]
  obtain ⟨r, hr⟩ := exists_of_isIntegral_algebraMap' (L := L) (hsq ▸ hx.pow 2)
  set r' : B := algebraMap U B r
  have hr' : (r' : K) = c₁ ^ 2 * f := by rw [← hr]; rfl
  have hr'm : r' ∈ maximalIdeal B := by
    by_contra h
    have hu := IsLocalRing.notMem_maximalIdeal.mp h
    have hc₁ : c₁ ≠ 0 := by
      rintro rfl
      exact hu.ne_zero (Subtype.ext (by rw [hr']; simp))
    refine false_of_eq_unit_mul_pow B hfm hf2 le_rfl hu (y := c₁⁻¹) ?_
    rw [hr']; field_simp
  refine isIntegral_of_pow_eq B hmU two_pos (Ideal.mul_mem_left _ (b ^ 2) hr'm) ?_
  rw [mul_pow, hsq, ← map_pow, ← map_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, hr']

include hmU hfm hf2 in
/-- **Stability, degree three.**  If `3` is a unit of `B` and `L = K(α)`, `α³ = f`, then for every
`U`-integral `x ∈ L` of trace zero and every `b ∈ B`, `b x` is `U`-integral.  Writing
`x = c₁α + c₂α²`, `x³ = e₂x + e₃` with `e₂ = 3c₁c₂f`, `e₃ = c₁³f + c₂³f²` in `U`; if `e₂` or `e₃`
were a unit of `B`, then `c₁³f` or `c₂³f²` would be, making `f ∈ 𝔪²`. -/
theorem stable_three (hfr : Module.finrank K L = 3) (h3 : IsUnit (3 : B)) {α : L}
    (hα : α ^ 3 = algebraMap K L f) (htrα : Algebra.trace K L α = 0)
    (htrα2 : Algebra.trace K L (α ^ 2) = 0)
    (hdec : ∀ x : L, ∃ c₀ c₁ c₂ : K,
      x = algebraMap K L c₀ + algebraMap K L c₁ * α + algebraMap K L c₂ * α ^ 2)
    (x : L) (hx : IsIntegral U x) (htr : Algebra.trace K L x = 0) (b : B) :
    IsIntegral U (algebraMap K L b * x) := by
  have h3K : (3 : K) ≠ 0 := by
    intro h
    exact h3.ne_zero (Subtype.ext ((map_ofNat B.val 3).trans h))
  have h3K' : ((h3.unit⁻¹ : Bˣ) : K) * 3 = 1 := by
    have h := congrArg (fun z : B => (z : K)) h3.val_inv_mul
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at h
    rwa [show ((3 : B) : K) = 3 from map_ofNat B.val 3] at h
  obtain ⟨c₀, c₁, c₂, rfl⟩ := hdec x
  have htr' := htr
  rw [map_add, map_add, Algebra.trace_algebraMap, trace_algebraMap_mul, trace_algebraMap_mul,
    htrα, htrα2, hfr, mul_zero, mul_zero, add_zero, add_zero, nsmul_eq_mul] at htr'
  have hc₀ : c₀ = 0 := by
    rcases mul_eq_zero.mp htr' with h | h
    · exact absurd (by exact_mod_cast h) h3K
    · exact h
  subst hc₀
  rw [map_zero, zero_add] at hx htr ⊢
  set x := algebraMap K L c₁ * α + algebraMap K L c₂ * α ^ 2 with hxdef
  set F : K := (f : K)
  set e₂ : K := 3 * c₁ * c₂ * F
  set e₃ : K := c₁ ^ 3 * F + c₂ ^ 3 * F ^ 2
  have hcube : x ^ 3 = algebraMap K L e₂ * x + algebraMap K L e₃ := by
    simp only [hxdef, e₂, e₃, map_add, map_mul, map_pow, map_ofNat]
    linear_combination (algebraMap K L c₁ ^ 3 + 3 * algebraMap K L c₁ ^ 2 * algebraMap K L c₂ * α +
      3 * algebraMap K L c₁ * algebraMap K L c₂ ^ 2 * α ^ 2 +
      algebraMap K L c₂ ^ 3 * (α ^ 3 + algebraMap K L F)) * hα
  by_cases hxr : x ∈ (algebraMap K L).range
  · obtain ⟨k, hk⟩ := hxr
    rw [← hk, Algebra.trace_algebraMap, hfr, nsmul_eq_mul] at htr
    have hk0 : k = 0 := (mul_eq_zero.mp htr).resolve_left (by exact_mod_cast h3K)
    rw [← hk, hk0, map_zero, mul_zero]
    exact isIntegral_zero
  have hmin : minpoly K x = X ^ 3 - C e₂ * X - C e₃ :=
    minpoly_eq_of_finrank_three hfr hxr (by monicity!) (by compute_degree!)
      (by simp [hcube])
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' K hx
  rw [hmin] at hmap
  have he₂ : algebraMap U K (-(minpoly U x).coeff 1) = e₂ := by
    have := congrArg (fun P : K[X] => P.coeff 1) hmap
    simp only [coeff_map] at this
    rw [map_neg, ← this]; simp
  have he₃ : algebraMap U K (-(minpoly U x).coeff 0) = e₃ := by
    have := congrArg (fun P : K[X] => P.coeff 0) hmap
    simp only [coeff_map] at this
    rw [map_neg, ← this]; simp
  set E₂ : B := algebraMap U B (-(minpoly U x).coeff 1)
  set E₃ : B := algebraMap U B (-(minpoly U x).coeff 0)
  have hE₂ : (E₂ : K) = e₂ := he₂
  have hE₃ : (E₃ : K) = e₃ := he₃
  -- `a = c₁³f` and `d = c₂³f²` are roots of `Y² - e₃Y + (e₂/3)³`, hence lie in `B`.
  set PP : B := ↑h3.unit⁻¹ * E₂
  have hPP : (PP : K) = c₁ * c₂ * F := by
    simp only [PP, Subalgebra.coe_mul, hE₂, e₂]
    linear_combination c₁ * c₂ * F * h3K'
  have ha : c₁ ^ 3 * F ∈ B := mem_of_isIntegral B (isIntegral_of_quadratic E₃ (PP ^ 3) (by
    change _ = (E₃ : K) * _ - ((PP ^ 3 : B) : K)
    rw [Subalgebra.coe_pow, hE₃, hPP]
    ring))
  have hd : c₂ ^ 3 * F ^ 2 ∈ B := mem_of_isIntegral B (isIntegral_of_quadratic E₃ (PP ^ 3) (by
    change _ = (E₃ : K) * _ - ((PP ^ 3 : B) : K)
    rw [Subalgebra.coe_pow, hE₃, hPP]
    ring))
  set aB : B := ⟨_, ha⟩
  set dB : B := ⟨_, hd⟩
  have hsum : E₃ = aB + dB := Subtype.ext (by simp [hE₃, aB, dB, e₃])
  have hprod : PP ^ 3 = aB * dB := Subtype.ext (by simp [hPP, aB, dB]; ring)
  -- neither `a` nor `d` is a unit
  have hFm : F ∈ B := f.property
  have hna : ¬ IsUnit aB := by
    intro hu
    have hc₁ : c₁ ≠ 0 := by
      rintro rfl
      exact hu.ne_zero (Subtype.ext (by simp [aB]))
    refine false_of_eq_unit_mul_pow B hfm hf2 (show 2 ≤ 3 by norm_num) hu (y := c₁⁻¹) ?_
    change F = c₁ ^ 3 * F * c₁⁻¹ ^ 3
    field_simp
  have hnd : ¬ IsUnit dB := by
    intro hu
    have hc₂ : c₂ ≠ 0 := by
      rintro rfl
      exact hu.ne_zero (Subtype.ext (by simp [dB]))
    -- `y = c₂⁻¹` and `t = f c₂` lie in `𝔪`, and `f = t y ∈ 𝔪²`.
    have hy : c₂⁻¹ ∈ B := by
      refine mem_of_pow_mem B (k := 3) (by norm_num) ?_
      have : c₂⁻¹ ^ 3 = ((↑hu.unit⁻¹ * f ^ 2 : B) : K) := by
        have hinv : ((hu.unit⁻¹ : Bˣ) : K) * (c₂ ^ 3 * F ^ 2) = 1 := by
          have h := congrArg (fun z : B => (z : K)) hu.val_inv_mul
          simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at h
          exact h
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
        calc c₂⁻¹ ^ 3 = ((hu.unit⁻¹ : Bˣ) : K) * (c₂ ^ 3 * F ^ 2) * c₂⁻¹ ^ 3 := by
              rw [hinv, one_mul]
          _ = ((hu.unit⁻¹ : Bˣ) : K) * F ^ 2 := by field_simp
      rw [this]; exact Subtype.property _
    have ht : F * c₂ ∈ B := by
      refine mem_of_pow_mem B (k := 3) (by norm_num) ?_
      have : (F * c₂) ^ 3 = ((f * dB : B) : K) := by simp [dB, F]; ring
      rw [this]; exact Subtype.property _
    set yB : B := ⟨_, hy⟩
    set tB : B := ⟨_, ht⟩
    have hfty : f = tB * yB := Subtype.ext (by simp [tB, yB, F]; field_simp)
    have hym : yB ∈ maximalIdeal B := by
      by_contra h
      have hyu := IsLocalRing.notMem_maximalIdeal.mp h
      have : f ^ 2 = dB * yB ^ 3 := Subtype.ext (by simp [dB, yB, F]; field_simp)
      exact (mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ hfm 2 two_pos)
        (this ▸ hu.mul (hyu.pow 3))
    have htm : tB ∈ maximalIdeal B := by
      have : tB ^ 3 = f * dB := Subtype.ext (by simp [tB, dB, F]; ring)
      exact (maximalIdeal.isMaximal B).isPrime.mem_of_pow_mem 3
        (this ▸ Ideal.mul_mem_right _ _ hfm)
    exact hf2 (hfty ▸ (pow_two (maximalIdeal B)).symm ▸ Ideal.mul_mem_mul htm hym)
  have hE₂m : E₂ ∈ maximalIdeal B := by
    by_contra h
    have hu : IsUnit PP := (Units.isUnit _).mul (IsLocalRing.notMem_maximalIdeal.mp h)
    exact hna (isUnit_of_mul_isUnit_left (hprod ▸ hu.pow 3))
  have hE₃m : E₃ ∈ maximalIdeal B := by
    by_contra h
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      (hsum ▸ IsLocalRing.notMem_maximalIdeal.mp h) with h' | h'
    · exact hna h'
    · exact hnd h'
  obtain ⟨s₂, hs₂⟩ := hmU _ (Ideal.mul_mem_left _ (b ^ 2) hE₂m)
  obtain ⟨s₃, hs₃⟩ := hmU _ (Ideal.mul_mem_left _ (b ^ 3) hE₃m)
  refine isIntegral_of_cubic s₂ s₃ ?_
  rw [IsScalarTower.algebraMap_apply U K L, IsScalarTower.algebraMap_apply U K L, hs₂, hs₃,
    Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow, hE₂, hE₃,
    mul_pow, hcube]
  simp only [e₂, e₃, map_mul, map_pow, map_add, map_ofNat]
  ring

include hmU hfm hf2 in
/-- **Kummer obstruction.**  Let `U` be an N-2 integrally closed domain with fraction field `K`
and `B ⊆ K` an integrally closed local overring whose maximal ideal lies in `U`.  If
`f ∈ 𝔪_B ∖ 𝔪_B²`, then `B` is integral over `U`.  Take `p ∈ {2, 3}` invertible in `B` and
`L = K(f^{1/p})`; the integral closure of `U` in `L` is finite (N-2), and the trace projection
(`isIntegral_of_trace_stable`) applies by `stable_two` / `stable_three`. -/
theorem isIntegral_of_kummer (hN2 : IsN2 U) (b : B) : IsIntegral U (b : K) := by
  have hf0 : (f : K) ≠ 0 := by
    intro h
    exact hf2 ((Subtype.ext h : f = 0) ▸ Ideal.zero_mem _)
  obtain ⟨p, hp, hpB⟩ : ∃ p : ℕ, (p = 2 ∨ p = 3) ∧ IsUnit (p : B) := by
    by_cases h2 : IsUnit (2 : B)
    · exact ⟨2, Or.inl rfl, by exact_mod_cast h2⟩
    refine ⟨3, Or.inr rfl, ?_⟩
    by_contra h3
    have h2m : (2 : B) ∈ maximalIdeal B := h2
    have h3m : ((3 : ℕ) : B) ∈ maximalIdeal B := h3
    have : (1 : B) ∈ maximalIdeal B := by
      have := sub_mem h3m h2m
      norm_num at this
    exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have hpp : p.Prime := by rcases hp with rfl | rfl; exacts [Nat.prime_two, Nat.prime_three]
  have hp2 : 2 ≤ p := hpp.two_le
  set P : K[X] := X ^ p - C (f : K) with hPdef
  have hirr : Irreducible P := irreducible_X_pow_sub_C_of_prime hpp fun y hy =>
    false_of_eq_unit_mul_pow B hfm hf2 (y := y) hp2 isUnit_one (by simp [hy])
  have hP0 : P ≠ 0 := hirr.ne_zero
  have : Fact (Irreducible P) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hP0
  have : FiniteDimensional K (AdjoinRoot P) := pb.finite
  have hdim : pb.dim = p := by
    rw [AdjoinRoot.powerBasis_dim, hPdef, natDegree_X_pow_sub_C]
  have hfr : Module.finrank K (AdjoinRoot P) = p := by rw [pb.finrank, hdim]
  set α : AdjoinRoot P := AdjoinRoot.root P
  have hα : α ^ p = algebraMap K (AdjoinRoot P) f := by
    have := AdjoinRoot.eval₂_root P
    rw [hPdef, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
    rw [AdjoinRoot.algebraMap_eq]; exact this
  have hminα : minpoly K α = P := by
    rw [AdjoinRoot.minpoly_root hP0, hPdef, leadingCoeff_X_pow_sub_C (by omega), inv_one, C_1,
      mul_one]
  have htrα : Algebra.trace K (AdjoinRoot P) α = 0 := trace_eq_zero_of_minpoly hp2 hminα
  have hαint : IsIntegral U α := isIntegral_of_pow_eq B hmU (by omega) hfm hα
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega), eq_comm, map_eq_zero_iff _ (algebraMap K _).injective] at hα
    exact hf0 hα
  have hαr : α ∉ (algebraMap K (AdjoinRoot P)).range := by
    rw [← minpoly.natDegree_eq_one_iff, hminα, hPdef, natDegree_X_pow_sub_C]; omega
  have hdec : ∀ x : AdjoinRoot P, ∃ c : ℕ → K,
      x = ∑ i ∈ Finset.range p, algebraMap K (AdjoinRoot P) (c i) * α ^ i := by
    intro x
    obtain ⟨q, hq, rfl⟩ := pb.exists_eq_aeval x
    refine ⟨q.coeff, ?_⟩
    rw [hdim] at hq
    rw [aeval_eq_sum_range' hq, AdjoinRoot.powerBasis_gen]
    simp_rw [Algebra.smul_def]
    rfl
  have hfin := hN2 K (AdjoinRoot P) inferInstance
  rcases hp with rfl | rfl
  · refine isIntegral_of_trace_stable B 2 hfr hpB hfin ?_ hα0 hαint htrα b
    refine stable_two B hmU hfm hf2 hfr (by exact_mod_cast hpB) hα htrα (fun x => ?_)
    obtain ⟨c, hc⟩ := hdec x
    refine ⟨c 0, c 1, ?_⟩
    simpa [Finset.sum_range_succ] using hc
  · have hα2r : α ^ 2 ∉ (algebraMap K (AdjoinRoot P)).range := by
      rintro ⟨k, hk⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [map_zero] at hk
        exact hα0 (pow_eq_zero_iff (by norm_num) |>.mp hk.symm)
      refine hαr ⟨(f : K) / k, ?_⟩
      have h3 : α * algebraMap K _ k = algebraMap K _ f := by rw [hk, ← pow_succ']; exact hα
      rw [map_div₀, ← h3,
        mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (algebraMap K _).injective).mpr hk0)]
    have hmin2 : minpoly K (α ^ 2) = X ^ 3 - C ((f : K) ^ 2) :=
      minpoly_eq_of_finrank_three hfr hα2r (monic_X_pow_sub_C _ (by norm_num))
        (natDegree_X_pow_sub_C _) (by
          rw [aeval_sub, aeval_X_pow, aeval_C, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hα,
            map_pow, sub_self])
    have htrα2 := trace_eq_zero_of_minpoly (by norm_num) hmin2
    refine isIntegral_of_trace_stable B 3 hfr hpB hfin ?_ hα0 hαint htrα b
    refine stable_three B hmU hfm hf2 hfr (by exact_mod_cast hpB) hα htrα htrα2 (fun x => ?_)
    obtain ⟨c, hc⟩ := hdec x
    refine ⟨c 0, c 1, c 2, ?_⟩
    simpa [Finset.sum_range_succ] using hc

end Stable

end Kummer

/-! ### The divided prime of a normal linearly compact local domain -/

section Divided

open MaximalRing

variable {U : Type u} [CommRing U]

/-- `x` is *good* if `x ≠ 0` and `⋂ₙ xⁿU ≠ 0`. -/
def Good (x : U) : Prop := x ≠ 0 ∧ powInf x ≠ ⊥

theorem good_of_dvd {x y : U} (hx : Good x) (h : y ∣ x) : Good y := by
  refine ⟨fun hy => hx.1 (zero_dvd_iff.mp (hy ▸ h)), fun hy => hx.2 (eq_bot_iff.mpr ?_)⟩
  intro d hd
  rw [← hy, mem_powInf]
  exact fun n => Ideal.mem_span_singleton.mpr
    ((pow_dvd_pow_of_dvd h n).trans (Ideal.mem_span_singleton.mp (mem_powInf.mp hd n)))

theorem good_mul [IsDomain U] {x y : U} (hx : Good x) (hy : Good y) : Good (x * y) := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx.2
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy.2
  refine ⟨mul_ne_zero hx.1 hy.1, (Submodule.ne_bot_iff _).mpr ⟨c * d, ?_, mul_ne_zero hc0 hd0⟩⟩
  refine mem_powInf.mpr fun n => Ideal.mem_span_singleton.mpr ?_
  rw [mul_pow]
  exact mul_dvd_mul (Ideal.mem_span_singleton.mp (mem_powInf.mp hc n))
    (Ideal.mem_span_singleton.mp (mem_powInf.mp hd n))

theorem good_one [Nontrivial U] : Good (1 : U) :=
  ⟨one_ne_zero, (Submodule.ne_bot_iff _).mpr ⟨1, mem_powInf.mpr fun n => by simp, one_ne_zero⟩⟩

variable [IsDomain U] [IsLocalRing U] [IsIntegrallyClosed U] (hlc : IsLinearlyCompact U U)
include hlc

/-- A good element is comparable with everything. -/
theorem Good.dvd_or_dvd {x : U} (hx : Good x) (b : U) : x ∣ b ∨ b ∣ x :=
  dvd_or_dvd_of_powInf_ne_bot hlc hx.2 b

/-- The non-good elements form an ideal `Q`. -/
def badIdeal : Ideal U where
  carrier := {x | ¬ Good x}
  zero_mem' := fun h => h.1 rfl
  add_mem' := by
    intro a b ha hb hab
    have ha' : (a + b) ∣ a := ((Good.dvd_or_dvd hlc hab a).resolve_right
      fun h => ha (good_of_dvd hab h))
    have hb' : (a + b) ∣ b := ((Good.dvd_or_dvd hlc hab b).resolve_right
      fun h => hb (good_of_dvd hab h))
    obtain ⟨s, hs⟩ := ha'
    obtain ⟨t, ht⟩ := hb'
    have hst : s + t = 1 := by
      have : (a + b) * (s + t) = (a + b) * 1 := by rw [mul_one]; linear_combination -hs - ht
      exact mul_left_cancel₀ hab.1 this
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hst ▸ isUnit_one : IsUnit (s + t))
      with h | h
    · refine ha (good_of_dvd hab ⟨↑h.unit⁻¹, ?_⟩)
      calc a + b = (a + b) * s * ↑h.unit⁻¹ := by rw [mul_assoc, h.mul_val_inv, mul_one]
        _ = a * ↑h.unit⁻¹ := by rw [← hs]
    · refine hb (good_of_dvd hab ⟨↑h.unit⁻¹, ?_⟩)
      calc a + b = (a + b) * t * ↑h.unit⁻¹ := by rw [mul_assoc, h.mul_val_inv, mul_one]
        _ = b * ↑h.unit⁻¹ := by rw [← ht]
  smul_mem' := fun r x hx h => hx (good_of_dvd h (dvd_mul_left x r))

theorem mem_badIdeal {x : U} : x ∈ badIdeal hlc ↔ ¬ Good x := Iff.rfl

instance badIdeal_isPrime : (badIdeal hlc).IsPrime where
  ne_top' := fun h => (mem_badIdeal hlc).mp (h ▸ Submodule.mem_top (x := (1 : U))) good_one
  mem_or_mem' := by
    intro x y hxy
    by_contra h
    push Not at h
    exact hxy (good_mul ((not_not.mp ((not_congr (mem_badIdeal hlc)).mp h.1)))
      (not_not.mp ((not_congr (mem_badIdeal hlc)).mp h.2)))

/-- `Q` is divided: a good element divides every element of `Q`, with cofactor in `Q`. -/
theorem exists_mem_badIdeal_of_good {g q : U} (hg : Good g) (hq : q ∈ badIdeal hlc) :
    ∃ q' ∈ badIdeal hlc, q = g * q' := by
  obtain ⟨q', rfl⟩ := (Good.dvd_or_dvd hlc hg q).resolve_right fun h => hq (good_of_dvd hg h)
  exact ⟨q', fun h => hq (good_mul hg h), rfl⟩

end Divided

/-! ### The main dichotomy -/

section Main

open MaximalRing

variable {U : Type u} [CommRing U] [IsDomain U] [IsLocalRing U] [IsIntegrallyClosed U]

/-- **Non-valuation branch.**  An N-2 integrally closed linearly compact local domain that is not
Noetherian is a valuation ring.

Let `Q` be the ideal of non-good elements (`badIdeal`).  If no nonzero nonunit is good,
`valuationRing_or_isNoetherianRing_of_powInf` applies to `U`.  If `Q = 0`, every nonzero element
is good, hence comparable with everything.  Otherwise `Q` is a nonzero divided prime and
`B = U_Q ⊆ K` is linearly compact (`c B ⊆ U` for `0 ≠ c ∈ Q`), integrally closed, local, and every
nonzero nonunit `w` of `B` has `⋂ wⁿB = 0` (a nonzero element there would make an element of `Q`
good).  `valuationRing_or_isNoetherianRing_of_powInf` makes `B` a valuation ring or Noetherian.
A valuation ring `B` makes `U` one
(divisibility in `B` descends since good elements are comparable).  A Noetherian `B` has
`𝔪_B ≠ 𝔪_B²`, and `isIntegral_of_kummer` then makes `B` integral over `U`, absurd since
`B ∋ u⁻¹` for a good nonunit `u`. -/
theorem valuationRing_of_isN2 (hlc : IsLinearlyCompact U U) (hN2 : IsN2 U)
    (hN : ¬ IsNoetherianRing U) : ValuationRing U := by
  classical
  by_cases hall : ∀ x : U, x ≠ 0 → ¬ IsUnit x → powInf x = ⊥
  · exact (MaximalRingLemmaX.valuationRing_or_isNoetherianRing_of_powInf hlc hall).resolve_right hN
  push Not at hall
  obtain ⟨u, hu0, huu, hupow⟩ := hall
  have hu : Good u := ⟨hu0, hupow⟩
  set Q := badIdeal hlc
  have hgood : ∀ x : U, x ∉ Q → Good x := fun x hx => not_not.mp hx
  by_cases hQ : Q = ⊥
  · refine ValuationRing.iff_dvd_total.mpr ⟨fun a b => ?_⟩
    by_cases ha : a = 0
    · exact Or.inr (ha ▸ dvd_zero b)
    exact Good.dvd_or_dvd hlc (hgood a fun h => ha (by rwa [hQ, Ideal.mem_bot] at h)) b
  obtain ⟨c, hcQ, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  let K := FractionRing U
  have hinj := IsFractionRing.injective U K
  have hle : Q.primeCompl ≤ nonZeroDivisors U := Ideal.primeCompl_le_nonZeroDivisors Q
  let B : Subalgebra U K := Localization.subalgebra.ofField K Q.primeCompl hle
  have memB : ∀ x : K, x ∈ B ↔ ∃ (a s : U) (_ : s ∈ Q.primeCompl),
      x = algebraMap U K a * (algebraMap U K s)⁻¹ := fun x => Iff.rfl
  have : IsLocalization.AtPrime B Q := Localization.subalgebra.isLocalization_ofField K _ hle
  have : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B Q
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_isLocalization B Q.primeCompl hle
  have hsK : ∀ s : U, s ∈ Q.primeCompl → algebraMap U K s ≠ 0 := fun s hs h =>
    hs (by rw [(map_eq_zero_iff _ hinj).mp h]; exact Q.zero_mem)
  -- every element of `B` becomes integral after multiplying by `c`
  have hcB : ∀ x ∈ B, ∃ r : U, algebraMap U K r = algebraMap U K c * x := by
    intro x hx
    obtain ⟨a, s, hs, rfl⟩ := (memB x).mp hx
    obtain ⟨e, -, he⟩ := exists_mem_badIdeal_of_good hlc (hgood s hs) hcQ
    refine ⟨e * a, ?_⟩
    rw [he, map_mul, map_mul]
    field_simp [hsK s hs]
  -- the non-units of `B` are the elements of `Q`
  have hnonunit : ∀ y : B, ¬ IsUnit y → ∃ q ∈ Q, algebraMap U K q = y := by
    intro y hy
    obtain ⟨a, s, hs, hys⟩ := (memB y).mp y.property
    by_cases ha : a ∈ Q
    · obtain ⟨q, hq, rfl⟩ := exists_mem_badIdeal_of_good hlc (hgood s hs) ha
      refine ⟨q, hq, ?_⟩
      rw [hys, map_mul]; field_simp [hsK s hs]
    · exfalso
      have haK := hsK a ha
      refine hy (IsUnit.of_mul_eq_one (⟨algebraMap U K s * (algebraMap U K a)⁻¹,
        (memB _).mpr ⟨s, a, ha, rfl⟩⟩ : B) (Subtype.ext ?_))
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, hys]
      field_simp [hsK s hs]
  have hcK : algebraMap U K c ≠ 0 := (map_ne_zero_iff _ hinj).mpr hc0
  -- `B` is linearly compact
  have hlcB : IsLinearlyCompact B B := by
    let f : U →ₗ[U] K :=
      (LinearMap.mulRight U (algebraMap U K c)⁻¹).comp (Algebra.linearMap U K)
    let P : Submodule U U := (Subalgebra.toSubmodule B).comap f
    let g : P →ₗ[U] B :=
      { toFun := fun r => ⟨f r, r.property⟩
        map_add' := fun x y => Subtype.ext (by simp)
        map_smul' := fun s x => Subtype.ext (f.map_smul s x) }
    have hg : Function.Surjective g := by
      intro z
      obtain ⟨r, hr⟩ := hcB z z.property
      have hfr : f r = z := by
        simp only [f, LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply,
          LinearMap.mulRight_apply, hr]
        field_simp
      exact ⟨⟨r, show f r ∈ Subalgebra.toSubmodule B from hfr ▸ z.property⟩, Subtype.ext hfr⟩
    exact ((hlc.of_le P).of_surjective g hg).of_restrictScalars
  -- the `valuationRing_or_isNoetherianRing_of_powInf` hypothesis for `B`
  have hpowB : ∀ w : B, w ≠ 0 → ¬ IsUnit w → powInf w = ⊥ := by
    intro w hw0 hwu
    obtain ⟨q, hqQ, hq⟩ := hnonunit w hwu
    by_contra hne
    obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨e, he⟩ := hcB d d.property
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, mul_eq_zero] at he
      exact he.elim hcK fun h => hd0 (Subtype.ext h)
    refine hqQ ⟨fun h => hw0 (Subtype.ext (by rw [← hq, h, map_zero]; rfl)),
      (Submodule.ne_bot_iff _).mpr ⟨e, mem_powInf.mpr fun n => ?_, he0⟩⟩
    obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp (mem_powInf.mp hd n)
    obtain ⟨r, hr⟩ := hcB β β.property
    refine Ideal.mem_span_singleton'.mpr ⟨r, hinj ?_⟩
    rw [map_mul, hr, map_pow, hq, he, ← hβ, Subalgebra.coe_mul, Subalgebra.coe_pow]
    ring
  rcases MaximalRingLemmaX.valuationRing_or_isNoetherianRing_of_powInf hlcB hpowB with hV | hNB
  · -- `B` valuation ⟹ `U` valuation
    refine ValuationRing.iff_dvd_total.mpr ⟨fun a b => ?_⟩
    by_cases ha : a ∈ Q
    swap
    · exact Good.dvd_or_dvd hlc (hgood a ha) b
    by_cases hb : b ∈ Q
    swap
    · exact (Good.dvd_or_dvd hlc (hgood b hb) a).symm
    have key : ∀ x y : U, algebraMap U B x ∣ algebraMap U B y → x ∣ y ∨ y ∣ x := by
      rintro x y ⟨β, hβ⟩
      obtain ⟨r, s, hs, hβK⟩ := (memB β).mp β.property
      have hsy : s * y = x * r := by
        refine hinj ?_
        have := congrArg Subtype.val hβ
        simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hβK] at this
        rw [map_mul, map_mul, this]
        field_simp [hsK s hs]
      rcases Good.dvd_or_dvd hlc (hgood s hs) r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · left; refine ⟨t, mul_left_cancel₀ (hgood s hs).1 ?_⟩
        rw [hsy]; ring
      · right; refine ⟨t, ?_⟩
        have hr0 : r ≠ 0 := fun h => (hgood _ hs).1 (by rw [h, zero_mul])
        refine mul_left_cancel₀ hr0 ?_
        linear_combination hsy.symm
    rcases ValuationRing.dvd_total (algebraMap U B a) (algebraMap U B b) with h | h
    · exact key a b h
    · exact (key b a h).symm
  · -- `B` Noetherian ⟹ contradiction with N-2
    exfalso
    have hmU : ∀ y ∈ IsLocalRing.maximalIdeal B, ∃ r : U, algebraMap U K r = y := by
      intro y hy
      obtain ⟨q, -, hq⟩ := hnonunit y ((IsLocalRing.mem_maximalIdeal y).mp hy)
      exact ⟨q, hq⟩
    obtain ⟨f, hfm, hf2⟩ :
        ∃ f ∈ IsLocalRing.maximalIdeal B, f ∉ IsLocalRing.maximalIdeal B ^ 2 := by
      by_contra! h
      have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal B)
        (IsLocalRing.maximalIdeal B) (IsNoetherian.noetherian _)
        (by rw [smul_eq_mul, ← pow_two]; exact h)
        (Ideal.jacobson_bot (R := B) ▸ IsLocalRing.maximalIdeal_le_jacobson ⊥)
      have hcm : algebraMap U B c ∈ IsLocalRing.maximalIdeal B := by
        rw [IsLocalRing.mem_maximalIdeal]
        rintro ⟨v, hv⟩
        obtain ⟨a, s, hs, hvK⟩ := (memB _).mp (v⁻¹ : Bˣ).val.property
        have h1 := congrArg Subtype.val v.mul_inv
        rw [hv, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hvK, Subalgebra.coe_one] at h1
        have : s = c * a := hinj (by
          rw [map_mul]; field_simp [hsK s hs] at h1 ⊢; linear_combination -h1)
        exact hs (this ▸ Q.mul_mem_right a hcQ)
      rw [hbot, Ideal.mem_bot] at hcm
      exact hc0 (hinj (by simpa using congrArg Subtype.val hcm))
    have huB : (algebraMap U K u)⁻¹ ∈ B := (memB _).mpr ⟨1, u, fun h => h hu, by simp⟩
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (isIntegral_of_kummer B hmU hfm hf2 hN2 ⟨_, huB⟩)
    refine huu (IsUnit.of_mul_eq_one r (hinj ?_))
    rw [map_mul, hr, map_one, mul_inv_cancel₀ ((map_ne_zero_iff _ hinj).mpr hu0)]

end Main

/-! ### The normalization of a non-Noetherian N-2 maximal domain -/

/-- **The non-valuation branch of `T_101935` is empty.**  If `A` is a non-Noetherian N-2 domain
that is linearly compact, its normalization `S` is a valuation ring.  `S` is a finite
`A`-module (N-2), hence linearly compact, local, integrally closed and N-2; it is not Noetherian,
since a strictly ascending chain of principal ideals of `A` stays strictly ascending in `S`
(a nonunit of `A` stays a nonunit in the integral extension `S`).  Conclude by
`valuationRing_of_isN2`. -/
theorem valuationRing_integralClosure {A : Type u} [CommRing A] [IsDomain A]
    (hJ : P138.IsJapanese A) (hlc : IsLinearlyCompact A A) (hN : ¬ IsNoetherianRing A) :
    ValuationRing (integralClosure A (FractionRing A)) := by
  let K := FractionRing A
  let S := integralClosure A K
  have hfin : Module.Finite A S := hJ K inferInstance
  have : IsIntegrallyClosed S := integralClosure.isIntegrallyClosedOfFiniteExtension K (L := K)
  have hinjS : Function.Injective (algebraMap A S) := by
    intro x y h
    exact IsFractionRing.injective A K (by simpa using congrArg Subtype.val h)
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr hinjS
  have hN2S : IsN2 S := (IsN2.of_isJapanese hJ).of_moduleFinite
  have hlcS : IsLinearlyCompact S S :=
    (NormalGoldman.isLinearlyCompact_of_finite (M := S) hlc).of_restrictScalars
  have : IsLocalRing S := isLocalRing_of_isLinearlyCompact hlcS
  refine valuationRing_of_isN2 hlcS hN2S fun hNS => ?_
  obtain ⟨z, ρ, hz0, hz, hρ⟩ := MaximalRing.exists_divisibility_chain hlc hN
  let I : ℕ →o Ideal S := ⟨fun n => Ideal.span {algebraMap A S (z n)}, monotone_nat_of_le_succ
    fun n => Ideal.span_singleton_le_span_singleton.mpr ⟨algebraMap A S (ρ n), by
      rw [hz n, map_mul]⟩⟩
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr hNS) I
  have hle : I (n + 1) ≤ I n := (hn (n + 1) (by omega)).symm.le
  obtain ⟨t, ht⟩ := Ideal.span_singleton_le_span_singleton.mp hle
  have hz1 : algebraMap A S (z (n + 1)) ≠ 0 := by
    rw [map_ne_zero_iff _ hinjS]
    rintro h
    exact hz0 (zero_dvd_iff.mp (h ▸ MaximalRing.dvd_of_chain hz (Nat.zero_le (n + 1))))
  have h1 : algebraMap A S (ρ n) * t = 1 := by
    refine mul_left_cancel₀ hz1 ?_
    have : algebraMap A S (z (n + 1)) = algebraMap A S (z n) * t := ht
    rw [hz n, map_mul] at this
    rw [mul_one]
    linear_combination -this
  exact (hρ n).2 ((IsUnit.of_mul_eq_one _ h1).of_map)

end MaximalJapanese

open IsLocalRing in
/-- **Assembly of the non-Noetherian case of `T_101935`.**  Given the valuation branch `hV` (a
domain whose normalization is a valuation ring and which is N-2 is universally Japanese), a
non-Noetherian N-2 maximal ring is universally Japanese: its normalization is a valuation ring by
`MaximalJapanese.valuationRing_integralClosure`. -/
theorem T_101935_not_isNoetherianRing_of_valuation {R : Type u} [Ring R] (h138 : P_138 R)
    (h171 : P_171 R) (hN : ¬ P_64.left R)
    (hV : ∀ {A : Type u} [CommRing A] [IsDomain A], P_138 A →
      ValuationRing (integralClosure A (FractionRing A)) → P_139 A) :
    P_139 R := by
  obtain ⟨hc, hlc⟩ := h171
  let : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨_, hdom, hJ⟩ := h138
  have : IsDomain R := hdom
  exact hV ⟨hc, hdom, hJ⟩ (MaximalJapanese.valuationRing_integralClosure hJ hlc hN)


end DartLean
