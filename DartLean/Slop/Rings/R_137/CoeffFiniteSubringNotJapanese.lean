module

public import DartLean.Slop.Valuation.CoeffFiniteSubringDVR
public import DartLean.Slop.CommutativeAlgebra.IntegralClosureTower
public import DartLean.Slop.RingProperties.P_138.Def

@[expose] public section

namespace DartLean

open PowerSeries

universe u v

/-! # `coeffFiniteSubring F` is not N-2 when `Kᵖ ⊆ F` and `[K : F] = ∞`

Let `K / F` be a field extension in characteristic `p` with `Kᵖ ⊆ F` and `[K : F] = ∞`, and let
`R = coeffFiniteSubring F ⊆ K⟦X⟧` (a DVR with uniformizer `X`, `CoeffFiniteSubringDVR.lean`).
This is the common shape of DaRT's `RING_000129` (`F = kᵖ`, `K = k`) and `RING_000137`
(`F = k`, `K ⊇ k` with `Kᵖ ⊆ k`).

Matsumura, *Commutative Algebra*, 2nd ed., (34.B), p. 260: since `K⟦X⟧ᵖ ⊆ R`, the quotient field
of `K⟦X⟧` is purely inseparable over `Frac R`, and `R` is not N-2.  Explicitly: pick
`bad = ∑ aᵢXⁱ ∈ K⟦X⟧ ∖ R` (`exists_not_coeffFinite`) and put `b = badᵖ ∈ R`.  `b` has no `p`-th
root in `Frac R`, so `L = Frac R (b^{1/p})` is a degree-`p` extension, and the elements

  `αₙ = (b^{1/p} − ∑_{i<n} aᵢXⁱ) / Xⁿ ∈ L`

are integral over `R` (`αₙᵖ = (∑_i a_{n+i}Xⁱ)ᵖ ∈ R`), satisfy `αₙ = aₙ + X·αₙ₊₁`, and none of
them lies in `R`.  By `not_module_finite_integralClosure_of_tower` the integral closure of `R` in
`L` is not a finite `R`-module. -/

namespace R_137

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K] (p : ℕ) [hp : Fact p.Prime]
  [CharP K p]

/-- The data of the construction in characteristic `p`: the hypothesis `Kᵖ ⊆ F` and a power
series `bad ∉ R`. -/
structure Data (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] (p : ℕ) where
  /-- `Kᵖ ⊆ F`. -/
  pow_mem_bot : ∀ c : K, c ^ p ∈ (⊥ : IntermediateField F K)
  /-- A power series outside `R`. -/
  bad : K⟦X⟧
  bad_not_mem : ¬ CoeffFinite F bad


-- `𝓡` is `R = coeffFiniteSubring F ⊆ K⟦X⟧`, for the section variables `F` and `K`
-- (`mkIdent` deliberately refers to them unhygienically).
local macro "𝓡" : term =>
  `(↥(coeffFiniteSubring (K := $(Lean.mkIdent `K)) $(Lean.mkIdent `F)))

instance : ExpChar K p := ExpChar.prime hp.out

instance : CharP K⟦X⟧ p :=
  charP_of_injective_algebraMap (PowerSeries.C_injective (R := K)) p

instance : ExpChar K⟦X⟧ p := ExpChar.prime hp.out

instance : CharP 𝓡 p :=
  (coeffFiniteSubring (K := K) F).subtype.charP Subtype.val_injective p

omit [CharP K p] hp in
/-- If `Kᵖ ⊆ F` (`p ≠ 0`), every element of `K` is integral over `F`: `c` is a root of
`Xᵖ − cᵖ`. -/
theorem isIntegral_of_pow_mem_bot (hp0 : p ≠ 0)
    (hbot : ∀ c : K, c ^ p ∈ (⊥ : IntermediateField F K)) (c : K) : IsIntegral F c := by
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp (hbot c)
  refine ⟨Polynomial.X ^ p - Polynomial.C a, Polynomial.monic_X_pow_sub_C _ hp0, ?_⟩
  simp [ha]

namespace Data

variable {p} (d : Data F K p)

include d in
omit [CharP K p] in
/-- Every element of `K` is integral over `F`. -/
theorem isIntegral (c : K) : IsIntegral F c :=
  isIntegral_of_pow_mem_bot p hp.out.ne_zero d.pow_mem_bot c

include d in
/-- **`K⟦X⟧ᵖ ⊆ R`.** -/
theorem pow_mem (f : K⟦X⟧) : f ^ p ∈ coeffFiniteSubring (K := K) F :=
  coeffFinite_pow_char p hp.out.ne_zero d.pow_mem_bot f

/-- `b = badᵖ ∈ R`: an element of `R` whose `p`-th root is not in `R`. -/
noncomputable def b : 𝓡 := ⟨d.bad ^ p, d.pow_mem _⟩

@[simp] theorem coe_b : (d.b : K⟦X⟧) = d.bad ^ p := rfl

/-- The truncation `∑_{i<n} aᵢXⁱ ∈ R` of `bad`. -/
noncomputable def trunc (n : ℕ) : 𝓡 :=
  ⟨((PowerSeries.trunc n d.bad : Polynomial K) : K⟦X⟧),
    trunc_mem_coeffFiniteSubring d.isIntegral n _⟩

/-- `(∑_i a_{n+i}Xⁱ)ᵖ ∈ R`. -/
noncomputable def shiftPow (n : ℕ) : 𝓡 := ⟨shiftCoeff n d.bad ^ p, d.pow_mem _⟩

/-- The `n`-th coefficient of `bad`, as a constant of `R`. -/
noncomputable def coeffConst (n : ℕ) : 𝓡 :=
  ⟨C (coeff n d.bad), C_mem_coeffFiniteSubring (d.isIntegral _)⟩

/-- `b = (trunc n)ᵖ + X^{np} · shiftPow n`. -/
theorem b_eq (n : ℕ) :
    d.b = d.trunc n ^ p + subX (K := K) F ^ (n * p) * d.shiftPow n := by
  apply Subtype.ext
  change d.bad ^ p = _
  have hsplit : d.bad = ((PowerSeries.trunc n d.bad : Polynomial K) : K⟦X⟧)
      + X ^ n * shiftCoeff n d.bad := by
    rw [← sub_trunc_eq n d.bad]
    ring
  calc d.bad ^ p
      = (((PowerSeries.trunc n d.bad : Polynomial K) : K⟦X⟧)
          + X ^ n * shiftCoeff n d.bad) ^ p := by rw [← hsplit]
    _ = ((PowerSeries.trunc n d.bad : Polynomial K) : K⟦X⟧) ^ p
          + (X : K⟦X⟧) ^ (n * p) * shiftCoeff n d.bad ^ p := by
        rw [add_pow_char, mul_pow, ← pow_mul]
    _ = _ := rfl

omit [CharP K p] in
/-- `trunc (n+1) = trunc n + aₙ·Xⁿ`. -/
theorem trunc_succ (n : ℕ) :
    d.trunc (n + 1) = d.trunc n + d.coeffConst n * subX (K := K) F ^ n := by
  apply Subtype.ext
  change ((PowerSeries.trunc (n + 1) d.bad : Polynomial K) : K⟦X⟧) =
    ((PowerSeries.trunc n d.bad : Polynomial K) : K⟦X⟧) + C (coeff n d.bad) * X ^ n
  ext i
  rw [map_add, coeff_coe_trunc, coeff_coe_trunc, coeff_C_mul, coeff_X_pow]
  rcases lt_trichotomy i n with h | h | h
  · have h1 : i < n + 1 := by omega
    have h2 : ¬ (i = n) := by omega
    simp [h, h1, h2]
  · subst h
    simp
  · have h1 : ¬ (i < n + 1) := by omega
    have h2 : ¬ (i < n) := by omega
    have h3 : ¬ (i = n) := by omega
    simp [h1, h2, h3]

/-! ## `b` has no `p`-th root in `Frac R`

`bad` is the only `p`-th root of `b` in `K⟦X⟧`, and `bad ∉ R`; a `p`-th root `r/s` in `Frac R`
gives `r = bad · s`, and dividing out the unit part of `s = Xⁿu` puts `Xⁿ · bad`, hence `bad`,
into `R`. -/

variable (Fr : Type*) [Field Fr] [Algebra 𝓡 Fr] [IsFractionRing 𝓡 Fr]

theorem no_pth_root (y : Fr) : y ^ p ≠ algebraMap 𝓡 Fr d.b := by
  intro hy
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors 𝓡) y
  have hspec : y * algebraMap 𝓡 Fr (s : 𝓡) = algebraMap 𝓡 Fr r := by
    rw [← hrs]; exact IsLocalization.mk'_spec _ _ _
  have h2 : r ^ p = d.b * (s : 𝓡) ^ p :=
    IsFractionRing.injective 𝓡 Fr (by rw [map_pow, ← hspec, mul_pow, hy, map_mul, map_pow])
  have h4 : (r : K⟦X⟧) = d.bad * ((s : 𝓡) : K⟦X⟧) := by
    refine frobenius_inj K⟦X⟧ p ?_
    have h := congrArg Subtype.val h2
    simp only [SubmonoidClass.coe_pow, Subring.coe_mul, coe_b] at h
    simpa [frobenius_def, mul_pow] using h
  have hs0 : (s : 𝓡) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  obtain ⟨n, u, hu⟩ := exists_X_pow_mul_unit (s : 𝓡) hs0
  have hscoe : ((s : 𝓡) : K⟦X⟧) = (X : K⟦X⟧) ^ n * ((u : 𝓡) : K⟦X⟧) := by
    rw [← hu, Subring.coe_mul, SubmonoidClass.coe_pow, coe_subX]
  have huu : ((u : 𝓡) : K⟦X⟧) * (((u⁻¹ : 𝓡ˣ) : 𝓡) : K⟦X⟧) = 1 := by
    rw [← Subring.coe_mul, u.mul_inv, Subring.coe_one]
  have h5 : (r : K⟦X⟧) * (((u⁻¹ : 𝓡ˣ) : 𝓡) : K⟦X⟧) = (X : K⟦X⟧) ^ n * d.bad := by
    rw [h4, hscoe]
    linear_combination ((X : K⟦X⟧) ^ n * d.bad) * huu
  have h6 : (r : K⟦X⟧) * (((u⁻¹ : 𝓡ˣ) : 𝓡) : K⟦X⟧) ∈ coeffFiniteSubring (K := K) F :=
    mul_mem r.property ((u⁻¹ : 𝓡ˣ) : 𝓡).property
  rw [h5] at h6
  exact d.bad_not_mem ((coeffFinite_X_pow_mul_iff n).mp h6)

/-! ## The degree-`p` purely inseparable extension `L = Frac R (b^{1/p})` -/

/-- `Xᵖ − b` over `Frac R`: irreducible, because `b` has no `p`-th root there. -/
noncomputable def insepPoly : Polynomial Fr :=
  Polynomial.X ^ p - Polynomial.C (algebraMap 𝓡 Fr d.b)

theorem irreducible_insepPoly : Irreducible (d.insepPoly Fr) :=
  irreducible_X_pow_sub_C_of_prime hp.out (d.no_pth_root Fr)

instance : Fact (Irreducible (d.insepPoly Fr)) := ⟨d.irreducible_insepPoly Fr⟩

/-- **`L = Frac R (b^{1/p})`**, a degree-`p` purely inseparable extension of `Frac R`. -/
noncomputable abbrev insepExt : Type _ := AdjoinRoot (d.insepPoly Fr)

/-- The `p`-th root of `b` in `L`. -/
noncomputable def insepRoot : d.insepExt Fr := AdjoinRoot.root (d.insepPoly Fr)

theorem insepRoot_pow : d.insepRoot Fr ^ p = algebraMap 𝓡 (d.insepExt Fr) d.b := by
  have h := AdjoinRoot.eval₂_root (d.insepPoly Fr)
  rw [insepPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    sub_eq_zero] at h
  rw [AdjoinRoot.algebraMap_eq' 𝓡]
  exact h

instance : Module.Finite Fr (d.insepExt Fr) :=
  (AdjoinRoot.powerBasis (d.irreducible_insepPoly Fr).ne_zero).finite

theorem insepExt_algebraMap_injective : Function.Injective (algebraMap 𝓡 (d.insepExt Fr)) := by
  rw [AdjoinRoot.algebraMap_eq' 𝓡]
  exact (AdjoinRoot.coe_injective' (f := d.insepPoly Fr)).comp (IsFractionRing.injective 𝓡 Fr)

/-- The root `b^{1/p}` is not in `Frac R`. -/
theorem insepRoot_notMem_range : d.insepRoot Fr ∉ Set.range (algebraMap Fr (d.insepExt Fr)) := by
  rintro ⟨z, hz⟩
  refine d.no_pth_root Fr z ?_
  have h1 : algebraMap Fr (d.insepExt Fr) (z ^ p) =
      algebraMap Fr (d.insepExt Fr) (algebraMap 𝓡 Fr d.b) := by
    rw [map_pow, hz, insepRoot_pow, AdjoinRoot.algebraMap_eq' 𝓡]
    rfl
  exact (AdjoinRoot.coe_injective' (f := d.insepPoly Fr)) h1

/-! ## The tower `αₙ` -/

/-- The uniformizer `X`, viewed in `L`. -/
noncomputable def xL : d.insepExt Fr := algebraMap 𝓡 (d.insepExt Fr) (subX (K := K) F)

theorem xL_ne_zero : d.xL Fr ≠ 0 := by
  intro h
  refine subX_ne_zero (K := K) (F := F) (d.insepExt_algebraMap_injective Fr ?_)
  rw [map_zero]; exact h

/-- **The tower** `αₙ = (b^{1/p} − ∑_{i<n} aᵢXⁱ)/Xⁿ ∈ L`. -/
noncomputable def towerElt (n : ℕ) : d.insepExt Fr :=
  (d.insepRoot Fr - algebraMap 𝓡 (d.insepExt Fr) (d.trunc n)) * (d.xL Fr)⁻¹ ^ n

/-- `αₙᵖ = (∑_i a_{n+i}Xⁱ)ᵖ ∈ R`. -/
theorem towerElt_pow (n : ℕ) :
    d.towerElt Fr n ^ p = algebraMap 𝓡 (d.insepExt Fr) (d.shiftPow n) := by
  have : CharP (d.insepExt Fr) p :=
    charP_of_injective_algebraMap (d.insepExt_algebraMap_injective Fr) p
  have : ExpChar (d.insepExt Fr) p := ExpChar.prime hp.out
  have hx : d.xL Fr ≠ 0 := d.xL_ne_zero Fr
  have hsub : d.b - d.trunc n ^ p = subX (K := K) F ^ (n * p) * d.shiftPow n := by
    rw [d.b_eq n]; ring
  rw [towerElt, mul_pow, sub_pow_char, insepRoot_pow, ← map_pow, ← map_sub, hsub, map_mul,
    map_pow, ← pow_mul]
  change d.xL Fr ^ (n * p) * _ * _ = _
  have h2 : d.xL Fr ^ (n * p) * (d.xL Fr)⁻¹ ^ (n * p) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
  linear_combination algebraMap 𝓡 (d.insepExt Fr) (d.shiftPow n) * h2

theorem towerElt_isIntegral (n : ℕ) : IsIntegral 𝓡 (d.towerElt Fr n) := by
  refine ⟨Polynomial.X ^ p - Polynomial.C (d.shiftPow n),
    Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  rw [towerElt_pow, sub_self]

/-- `αₙ = aₙ + X·αₙ₊₁`. -/
theorem towerElt_step (n : ℕ) :
    d.towerElt Fr n =
      algebraMap 𝓡 (d.insepExt Fr) (d.coeffConst n) + d.xL Fr * d.towerElt Fr (n + 1) := by
  have hx : d.xL Fr ≠ 0 := d.xL_ne_zero Fr
  have hxy : d.xL Fr * (d.xL Fr)⁻¹ = 1 := mul_inv_cancel₀ hx
  rw [towerElt, towerElt, d.trunc_succ n, map_add, map_mul, map_pow]
  change _ = _ + d.xL Fr * ((_ - (_ + _ * d.xL Fr ^ n)) * (d.xL Fr)⁻¹ ^ (n + 1))
  have h2 : d.xL Fr ^ n * (d.xL Fr)⁻¹ ^ n = 1 := by rw [← mul_pow, hxy, one_pow]
  linear_combination
    (-(d.insepRoot Fr - algebraMap 𝓡 (d.insepExt Fr) (d.trunc n) -
      algebraMap 𝓡 (d.insepExt Fr) (d.coeffConst n) * d.xL Fr ^ n) * (d.xL Fr)⁻¹ ^ n) * hxy
    + algebraMap 𝓡 (d.insepExt Fr) (d.coeffConst n) * h2

/-- No `αₙ` lies in `R`: otherwise `b^{1/p} = cₙ + Xⁿ·αₙ ∈ Frac R`. -/
theorem towerElt_notMem_range (n : ℕ) :
    d.towerElt Fr n ∉ Set.range (algebraMap 𝓡 (d.insepExt Fr)) := by
  rintro ⟨w, hw⟩
  have hx : d.xL Fr ≠ 0 := d.xL_ne_zero Fr
  have h2 : d.xL Fr ^ n * (d.xL Fr)⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
  refine (d.insepRoot_notMem_range Fr)
    ⟨algebraMap 𝓡 Fr (d.trunc n + subX (K := K) F ^ n * w), ?_⟩
  rw [← IsScalarTower.algebraMap_apply, map_add, map_mul, map_pow, hw, towerElt]
  change _ + d.xL Fr ^ n * _ = _
  linear_combination (d.insepRoot Fr - algebraMap 𝓡 (d.insepExt Fr) (d.trunc n)) * h2

/-- **The integral closure of `R` in `L = Frac R (b^{1/p})` is not a finite `R`-module.** -/
theorem not_module_finite_integralClosure :
    ¬ Module.Finite 𝓡 (integralClosure 𝓡 (d.insepExt Fr)) := by
  refine not_module_finite_integralClosure_of_tower (subX (K := K) F) ?_ (d.towerElt Fr)
    d.coeffConst (d.towerElt_isIntegral Fr) (d.towerElt_step Fr) (d.towerElt_notMem_range Fr)
  rw [maximalIdeal_eq_span_subX]
  exact Ideal.mem_span_singleton_self _

end Data

end R_137

/-- **`coeffFiniteSubring F ⊆ K⟦X⟧` is not N-2 (not Japanese)** when `K / F` is an infinite
extension in characteristic `p` with `Kᵖ ⊆ F`: the integral closure of `R` in the degree-`p`
purely inseparable extension `Frac R (b^{1/p})` is not a finite `R`-module. -/
theorem not_isJapanese_coeffFiniteSubring {F : Type u} {K : Type v} [Field F] [Field K]
    [Algebra F K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hbot : ∀ c : K, c ^ p ∈ (⊥ : IntermediateField F K)) (hinf : ¬ FiniteDimensional F K) :
    ¬ P138.IsJapanese ↥(coeffFiniteSubring (K := K) F) := by
  obtain ⟨bad, hbad⟩ := exists_not_coeffFinite hinf
  let d : R_137.Data F K p := ⟨hbot, bad, hbad⟩
  intro hJ
  have hfin : Module.Finite (FractionRing ↥(coeffFiniteSubring (K := K) F))
      (d.insepExt (FractionRing ↥(coeffFiniteSubring (K := K) F))) := inferInstance
  exact d.not_module_finite_integralClosure (FractionRing ↥(coeffFiniteSubring (K := K) F))
    (hJ _ hfin)

end DartLean
