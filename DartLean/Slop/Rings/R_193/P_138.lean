module

public import DartLean.Slop.Rings.R_193.Properties
public import DartLean.Slop.RingProperties.P_138.Def
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Tactic.ENatToNat
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

/-!
# `RING_000193 = Int(ℤ)` is not N-2

Let `D = Int(ℤ)`, `K = Frac D = ℚ(X)` and `L = K(θ)`, `θ² = X`.  We show that the integral closure
`D'` of `D` in `L` is not a finitely generated `D`-module.

* For `g ∈ D'` let `σ` be the conjugation `θ ↦ −θ`.  Both `θ(g − σg)` and `(g − σg)²` are
  `σ`-invariant, hence in `K`, and integral over `D`, hence in `D` (`D` is Prüfer, so integrally
  closed).  As `(θ(g − σg))² = X·(g − σg)²`, the polynomial `c(g) = θ(g − σg) ∈ D ⊆ ℚ[X]` is
  divisible by `X`: `c(g) = X·c₁(g)`, and `g ↦ c₁(g) ∈ ℚ[X]` is `D`-linear.
* For `n = 9ᴹ` and `h = binom(X − 1, n − 1) ∈ D` we have `X·h = n·binom(X, n)`, so
  `g_M = θ h / 3ᴹ` satisfies `g_M² = X h²/9ᴹ = binom(X, n)·h ∈ D`: `g_M ∈ D'`, with
  `c₁(g_M) = 2h/3ᴹ` and `h(n) = 1`.
* If `D' = Σ D gᵢ` then `c₁(g_M) = Σ rᵢ c₁(gᵢ)`; with `E ≠ 0` clearing the denominators of the
  `c₁(gᵢ)` (so that `E c₁(gᵢ) ∈ D`), evaluating at `n` gives `3ᴹ ∣ 2E` for every `M`.
-/

open Polynomial

namespace DartLean

namespace R_193

open R_193 R_193

/-- `Int(ℤ)` is integrally closed (it is Prüfer: its localizations are valuation rings). -/
theorem isIntegrallyClosed : IsIntegrallyClosed R_193 := by
  obtain ⟨_, _, hpr⟩ := P_112_R_193
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hpm => ?_
  have := hpm.isPrime
  have : ValuationRing (Localization.AtPrime p) := valuationRing_localization_atPrime hpr p
  have : IsDomain (Localization.AtPrime p) :=
    IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  infer_instance

/-! ### The polynomials `h_k = binom(X − 1, k)` -/

/-- `binom(X − 1, k)`. -/
noncomputable def hPoly (k : ℕ) : ℚ[X] := (binomialPoly k).comp (X - 1)

theorem hPoly_mem (k : ℕ) : hPoly k ∈ R_193 := by
  intro z
  obtain ⟨m, hm⟩ := binomialPoly_mem_R_193 k (z - 1)
  refine ⟨m, ?_⟩
  rw [hPoly, eval_comp]
  simpa using hm

/-- `X · binom(X − 1, k) = (k + 1) · binom(X, k + 1)`. -/
theorem X_mul_hPoly (k : ℕ) : X * hPoly k = C (((k + 1 : ℕ) : ℚ)) * binomialPoly (k + 1) := by
  rw [hPoly, binomialPoly, binomialPoly, descPochhammer_succ_left, mul_comp, C_comp]
  have h : (((k + 1 : ℕ) : ℚ)) * ((k + 1).factorial : ℚ)⁻¹ = (k.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [← mul_assoc (C _), ← C_mul, h]
  ring

theorem eval_hPoly (k : ℕ) : (hPoly k).eval (((k + 1 : ℕ) : ℚ)) = 1 := by
  have h := evalInt_binomialElt_natCast k k
  have h2 : ((evalInt (k : ℤ) (binomialElt k) : ℤ) : ℚ) = 1 := by
    rw [h, Nat.choose_self]; rfl
  rw [evalInt_apply, coe_binomialElt] at h2
  rw [hPoly, eval_comp]
  simpa using h2

/-! ### The quadratic extension `L = K(√X)` -/

/-- `X ∈ Int(ℤ)`. -/
noncomputable def Xd : R_193 := ⟨X, R_193_X_mem⟩

@[simp] theorem coe_Xd : ((Xd : R_193) : ℚ[X]) = X := rfl

theorem Xd_ne_zero : Xd ≠ 0 := fun h => X_ne_zero (congrArg Subtype.val h)

theorem coe_three : ((3 : R_193) : ℚ[X]) = 3 := by norm_cast

theorem coe_two : ((2 : R_193) : ℚ[X]) = 2 := by norm_cast

/-- `T² − X` over `K = Frac Int(ℤ)`. -/
noncomputable def fpoly : (FractionRing R_193)[X] :=
  X ^ 2 - C (algebraMap R_193 (FractionRing R_193) Xd)

theorem fpoly_monic : fpoly.Monic := monic_X_pow_sub_C _ two_ne_zero

theorem fpoly_natDegree : fpoly.natDegree = 2 := natDegree_X_pow_sub_C _

/-- `X` is not a square in `Frac Int(ℤ)` (degree parity). -/
theorem fpoly_irreducible : Irreducible fpoly := by
  rw [fpoly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [fpoly_natDegree])
    (by rw [fpoly_natDegree]; norm_num), Multiset.eq_zero_iff_forall_notMem]
  intro k hk
  rw [mem_roots fpoly_monic.ne_zero, IsRoot, fpoly, eval_sub, eval_pow, eval_X, eval_C,
    sub_eq_zero] at hk
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R_193) k
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hk
  have hk' : a ^ 2 = Xd * ((s : R_193) ^ 2) := IsFractionRing.injective _ (FractionRing R_193) hk
  have hs0 : (s : R_193) ≠ 0 := nonZeroDivisors.ne_zero s.property
  have hsQ : ((s : R_193) : ℚ[X]) ≠ 0 := fun h => hs0 (Subtype.ext h)
  have hQ : ((a : R_193) : ℚ[X]) ^ 2 = X * ((s : R_193) : ℚ[X]) ^ 2 := by
    have := congrArg (fun r : R_193 => (r : ℚ[X])) hk'
    simpa using this
  have haQ : ((a : R_193) : ℚ[X]) ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hQ
    exact mul_ne_zero X_ne_zero (pow_ne_zero 2 hsQ) hQ.symm
  have hdeg := congrArg natDegree hQ
  rw [natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero 2 hsQ), natDegree_pow, natDegree_X]
    at hdeg
  omega

section Ext

instance : Fact (Irreducible fpoly) := ⟨fpoly_irreducible⟩

local notation "𝕂" => FractionRing R_193
local notation "𝕃" => AdjoinRoot fpoly
local notation "θ" => AdjoinRoot.root fpoly

theorem theta_sq : θ ^ 2 = algebraMap 𝕂 𝕃 (algebraMap R_193 𝕂 Xd) := by
  have h : AdjoinRoot.mk fpoly (X ^ 2 - C (algebraMap R_193 𝕂 Xd)) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  rw [h, AdjoinRoot.algebraMap_eq]

theorem theta_mul_self : θ * θ = algebraMap R_193 𝕃 Xd := by
  rw [← sq, theta_sq, ← IsScalarTower.algebraMap_apply]

theorem algebraMap_RL_injective : Function.Injective (algebraMap R_193 𝕃) := by
  rw [IsScalarTower.algebraMap_eq R_193 𝕂 𝕃]
  exact (algebraMap 𝕂 𝕃).injective.comp (IsFractionRing.injective R_193 𝕂)

theorem theta_ne_zero : θ ≠ 0 := by
  intro h
  have := theta_mul_self
  rw [h, mul_zero, eq_comm, map_eq_zero_iff _ algebraMap_RL_injective] at this
  exact Xd_ne_zero this

/-- The conjugation `θ ↦ −θ`. -/
noncomputable def σ : 𝕃 →ₐ[𝕂] 𝕃 :=
  AdjoinRoot.liftAlgHom fpoly (Algebra.ofId 𝕂 𝕃) (-θ) (by
    change eval₂ ((Algebra.ofId 𝕂 𝕃 : 𝕂 →ₐ[𝕂] 𝕃) : 𝕂 →+* 𝕃) (-θ)
      (X ^ 2 - C (algebraMap R_193 𝕂 Xd)) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, theta_sq]
    simp)

@[simp] theorem σ_root : σ θ = -θ := AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem σ_algebraMap (k : 𝕂) : σ (algebraMap 𝕂 𝕃 k) = algebraMap 𝕂 𝕃 k := σ.commutes k

@[simp] theorem σ_algebraMap_R (d : R_193) : σ (algebraMap R_193 𝕃 d) = algebraMap R_193 𝕃 d := by
  rw [IsScalarTower.algebraMap_apply R_193 𝕂 𝕃, σ_algebraMap]

theorem σ_σ (z : 𝕃) : σ (σ z) = z := by
  have : σ.comp σ = AlgHom.id 𝕂 𝕃 := AdjoinRoot.algHom_ext (by simp)
  exact congrArg (fun φ : 𝕃 →ₐ[𝕂] 𝕃 => φ z) this

/-- Every element of `𝕃` is `a + bθ`. -/
theorem exists_decomp (z : 𝕃) : ∃ a b : 𝕂, z = algebraMap 𝕂 𝕃 a + algebraMap 𝕂 𝕃 b * θ := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  have hdeg : (g %ₘ fpoly).degree ≤ 1 := by
    have := degree_modByMonic_lt g fpoly_monic
    rw [degree_eq_natDegree fpoly_monic.ne_zero, fpoly_natDegree] at this
    exact Order.le_of_lt_succ this
  have hmk : AdjoinRoot.mk fpoly g = AdjoinRoot.mk fpoly (g %ₘ fpoly) := by
    conv_lhs => rw [← modByMonic_add_div g fpoly]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  set r := g %ₘ fpoly with hrdef
  have hr := eq_X_add_C_of_degree_le_one hdeg
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  rw [hmk]
  conv_lhs => rw [hr]
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  ring

/-- `σ`-invariant elements lie in `𝕂`. -/
theorem exists_of_σ_eq {z : 𝕃} (hz : σ z = z) : ∃ k : 𝕂, z = algebraMap 𝕂 𝕃 k := by
  obtain ⟨a, b, rfl⟩ := exists_decomp z
  refine ⟨a, ?_⟩
  rw [map_add, map_mul, σ_algebraMap, σ_algebraMap, σ_root] at hz
  have h2 : (2 : 𝕃) * algebraMap 𝕂 𝕃 b * θ = 0 := by linear_combination -hz
  have h2' : (2 : 𝕃) ≠ 0 := by
    have : (2 : 𝕃) = algebraMap R_193 𝕃 2 := by rw [map_ofNat]
    rw [this, Ne, map_eq_zero_iff _ algebraMap_RL_injective]
    intro h
    have := congrArg (fun r : R_193 => (r : ℚ[X])) h
    norm_num at this
  rcases mul_eq_zero.mp h2 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h h2'
    · rw [h, zero_mul, add_zero]
  · exact absurd h theta_ne_zero

/-- An element of `𝕂` integral over `Int(ℤ)` is in `Int(ℤ)`. -/
theorem exists_of_isIntegral {k : 𝕂} (hk : IsIntegral R_193 (algebraMap 𝕂 𝕃 k)) :
    ∃ d : R_193, algebraMap R_193 𝕃 d = algebraMap 𝕂 𝕃 k := by
  have := isIntegrallyClosed
  have hk' : IsIntegral R_193 k :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R_193 𝕂 𝕃) (algebraMap 𝕂 𝕃).injective).mp hk
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing R_193)).mp hk'
  exact ⟨y, by rw [IsScalarTower.algebraMap_apply R_193 𝕂 𝕃, hy]⟩

theorem theta_isIntegral : IsIntegral R_193 θ := by
  refine ⟨X ^ 2 - C Xd, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sq, theta_mul_self, sub_self]

/-- **The key invariant.**  For `g` integral over `Int(ℤ)`, `θ(g − σg) = X·c₁` for some
`c₁ ∈ ℚ[X]` (with `X·c₁ ∈ Int(ℤ)`). -/
theorem exists_c1 {g : 𝕃} (hg : IsIntegral R_193 g) :
    ∃ d : R_193, algebraMap R_193 𝕃 d = θ * (g - σ g) ∧ ∃ c1 : ℚ[X], (d : ℚ[X]) = X * c1 := by
  have hσg : IsIntegral R_193 (σ g) := hg.map (σ.restrictScalars R_193)
  have hu : IsIntegral R_193 (θ * (g - σ g)) := theta_isIntegral.mul (hg.sub hσg)
  have hv : IsIntegral R_193 ((g - σ g) ^ 2) := (hg.sub hσg).pow 2
  have hσu : σ (θ * (g - σ g)) = θ * (g - σ g) := by
    rw [map_mul, map_sub, σ_root, σ_σ]; ring
  have hσv : σ ((g - σ g) ^ 2) = (g - σ g) ^ 2 := by
    rw [map_pow, map_sub, σ_σ]; ring
  obtain ⟨k, hk⟩ := exists_of_σ_eq hσu
  obtain ⟨l, hl⟩ := exists_of_σ_eq hσv
  obtain ⟨d, hd⟩ := exists_of_isIntegral (hk ▸ hu)
  obtain ⟨e, he⟩ := exists_of_isIntegral (hl ▸ hv)
  refine ⟨d, hd.trans hk.symm, ?_⟩
  have hde : d ^ 2 = Xd * e := by
    apply algebraMap_RL_injective
    rw [map_pow, map_mul, hd, ← hk, he, ← hl, ← theta_mul_self]
    ring
  have hQ : ((d : R_193) : ℚ[X]) ^ 2 = X * (e : ℚ[X]) := by
    have := congrArg (fun r : R_193 => (r : ℚ[X])) hde
    simpa using this
  have hXd : X ∣ ((d : R_193) : ℚ[X]) := prime_X.dvd_of_dvd_pow (n := 2) ⟨_, hQ⟩
  obtain ⟨c1, hc1⟩ := hXd
  exact ⟨c1, hc1⟩

/-- `θ(g − σg)` is additive and `Int(ℤ)`-linear in `g`. -/
theorem theta_sub_sum {ι : Type*} (t : Finset ι) (r : ι → R_193) (x : ι → 𝕃) :
    θ * ((∑ i ∈ t, r i • x i) - σ (∑ i ∈ t, r i • x i)) =
      ∑ i ∈ t, algebraMap R_193 𝕃 (r i) * (θ * (x i - σ (x i))) := by
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, σ_algebraMap_R]
  ring

/-- **The witnesses `g_M = θ·h/3ᴹ`.**  For `n = k + 1 = 9ᴹ`, `g_M` is integral and
`θ(g_M − σg_M)` is `2X h / 3ᴹ`. -/
theorem witness (M : ℕ) :
    ∃ g : 𝕃, IsIntegral R_193 g ∧ ∀ d : R_193, algebraMap R_193 𝕃 d = θ * (g - σ g) →
      ((3 : R_193) ^ M * d : R_193) = 2 * Xd * ⟨hPoly (9 ^ M - 1), hPoly_mem _⟩ := by
  set k := 9 ^ M - 1 with hk
  have hk1 : k + 1 = 9 ^ M := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
  set hM : R_193 := ⟨hPoly k, hPoly_mem k⟩ with hhM
  set w : R_193 := binomialElt (k + 1) * hM with hw
  set t : R_193 := (3 : R_193) ^ M with ht
  have ht0 : algebraMap R_193 𝕂 t ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R_193 𝕂), ht]
    exact pow_ne_zero _ (fun h => by
      have := congrArg (fun r : R_193 => (r : ℚ[X])) h
      norm_num at this)
  -- `X h² = 9ᴹ w`
  have hkey : Xd * hM * hM = t * t * w := by
    apply Subtype.ext
    simp only [Subring.coe_mul, coe_Xd, hhM, hw, ht, coe_binomialElt, SubmonoidClass.coe_pow,
      coe_three]
    rw [← mul_assoc, X_mul_hPoly k, hk1, ← mul_pow]
    have h9 : (C (((9 ^ M : ℕ)) : ℚ) : ℚ[X]) = (3 * 3) ^ M := by
      rw [map_natCast]; push_cast; norm_num
    rw [h9]
  set β : 𝕂 := algebraMap R_193 𝕂 hM / algebraMap R_193 𝕂 t with hβ
  refine ⟨θ * algebraMap 𝕂 𝕃 β, ?_, fun d hd => ?_⟩
  · refine ⟨X ^ 2 - C w, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, theta_sq, ← map_pow, ← map_mul,
      IsScalarTower.algebraMap_apply R_193 𝕂 𝕃 w, sub_eq_zero]
    congr 1
    rw [hβ, div_pow]
    field_simp
    have := congrArg (algebraMap R_193 𝕂) hkey
    simp only [map_mul] at this
    linear_combination this
  · have hσ : θ * (θ * algebraMap 𝕂 𝕃 β - σ (θ * algebraMap 𝕂 𝕃 β)) =
        algebraMap 𝕂 𝕃 (2 * algebraMap R_193 𝕂 Xd * β) := by
      rw [map_mul, σ_root, σ_algebraMap, map_mul, map_mul, map_ofNat, ← theta_sq]
      ring
    rw [hσ, IsScalarTower.algebraMap_apply R_193 𝕂 𝕃] at hd
    have hd' := (algebraMap 𝕂 𝕃).injective hd
    apply IsFractionRing.injective R_193 𝕂
    rw [map_mul, hd', hβ, map_mul, map_mul, map_ofNat]
    field_simp

end Ext

end R_193

open R_193 R_193 in
/-- `RING_000193 × PROP_000138`: **`Int(ℤ)` is not N-2.**  See the module docstring. -/
@[dart_ring_property]
theorem not_P_138_R_193 : ¬ P_138 R_193 := by
  classical
  rintro ⟨_, _, hN2⟩
  have hfin : Module.Finite (FractionRing R_193) (AdjoinRoot fpoly) :=
    (AdjoinRoot.powerBasis fpoly_monic.ne_zero).finite
  have hD' := hN2 (AdjoinRoot fpoly) hfin
  obtain ⟨s, hs⟩ := hD'.fg_top
  choose d hd c1 hc1 using fun x : integralClosure R_193 (AdjoinRoot fpoly) => exists_c1 x.property
  choose En hEn hEmem using fun x : integralClosure R_193 (AdjoinRoot fpoly) =>
    exists_intCast_mul_mem (c1 x)
  set E : ℤ := ∏ x ∈ s, En x with hE
  have hE0 : E ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hEn x
  have hEmem' : ∀ x ∈ s, C (E : ℚ) * c1 x ∈ R_193 := by
    intro x hx
    obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem En hx
    rw [← hE] at hu
    rw [hu, Int.cast_mul, C_mul, mul_comm (C _) (C _), mul_assoc]
    exact R_193.mul_mem (R_193.intCast_C_mem u) (hEmem x)
  set M := 2 * E.natAbs + 1 with hMdef
  obtain ⟨g, hgint, hgd⟩ := witness M
  set g' : integralClosure R_193 (AdjoinRoot fpoly) := ⟨g, hgint⟩
  have hg'mem : g' ∈ Submodule.span R_193 (s : Set (integralClosure R_193 (AdjoinRoot fpoly))) := by
    rw [hs]; exact Submodule.mem_top
  obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.mp hg'mem
  -- compare the invariants
  have hdsum : d g' = ∑ x ∈ s, r x * d x := by
    apply algebraMap_RL_injective
    rw [hd, map_sum]
    have hg'v : (g' : AdjoinRoot fpoly) = ∑ x ∈ s, r x • (x : AdjoinRoot fpoly) := by
      rw [← hr]; simp
    rw [hg'v, theta_sub_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, hd]
  have hc1sum : c1 g' = ∑ x ∈ s, ((r x : R_193) : ℚ[X]) * c1 x := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    rw [← hc1, hdsum, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Subring.coe_mul, hc1]
    ring
  have h3 := hgd (d g') (hd g')
  -- in `ℚ[X]`: `3ᴹ X c₁ = 2 X h`
  have h4 : (3 : ℚ[X]) ^ M * c1 g' = 2 * hPoly (9 ^ M - 1) := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    have := congrArg (fun z : R_193 => (z : ℚ[X])) h3
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, coe_Xd, hc1, coe_three, coe_two] at this
    linear_combination this
  -- evaluate at `n = 9ᴹ`
  set n : ℕ := 9 ^ M - 1 with hn
  have hn1 : n + 1 = 9 ^ M := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
  let I : ℤ := ∑ x ∈ s, evalInt ((n + 1 : ℕ) : ℤ) (r x) *
    (if hx : x ∈ s then evalInt ((n + 1 : ℕ) : ℤ) ⟨C (E : ℚ) * c1 x, hEmem' x hx⟩ else 0)
  have hI : ((3 : ℚ) ^ M) * (I : ℚ) = 2 * E := by
    have h5 := congrArg (eval (((n + 1 : ℕ) : ℚ))) h4
    rw [eval_mul, eval_pow, eval_ofNat, eval_mul, eval_ofNat, eval_hPoly, mul_one, hc1sum,
      eval_finsetSum] at h5
    have hIc : (I : ℚ) =
        (E : ℚ) * ∑ x ∈ s, eval (((n + 1 : ℕ) : ℚ)) (((r x : R_193) : ℚ[X]) * c1 x) := by
      simp only [I, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hx, ↓reduceDIte]
      rw [evalInt_apply, evalInt_apply, eval_mul, eval_mul, eval_C]
      push_cast
      ring
    rw [hIc]
    linear_combination (E : ℚ) * h5
  have hI' : (3 : ℤ) ^ M * I = 2 * E := by exact_mod_cast hI
  have hdvd : (3 : ℤ) ^ M ∣ 2 * E := ⟨I, hI'.symm⟩
  have h2E : 2 * E ≠ 0 := mul_ne_zero two_ne_zero hE0
  have hle : (3 : ℤ) ^ M ≤ |2 * E| := Int.le_of_dvd (abs_pos.mpr h2E) ((dvd_abs _ _).mpr hdvd)
  have hMlt : (M : ℤ) < 3 ^ M := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
  have habs : |2 * E| = 2 * (E.natAbs : ℤ) := by rw [abs_mul, Int.abs_eq_natAbs]; simp
  have hMv : (M : ℤ) = 2 * (E.natAbs : ℤ) + 1 := by rw [hMdef]; push_cast; ring
  linarith

end DartLean
