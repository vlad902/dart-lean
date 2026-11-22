module

public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.Regular.StablyFinite
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.RingProperties.P_110.Def

@[expose] public section

/-! # `T₂(k)[X]` and `T₂(k)⟦X⟧` are not CS

`T₂(k)` (upper triangular `2 × 2` matrices over a field) is left CS (`isCSRing_UT`), but
`T₂(k)[X] ≅ T₂(k[X])` and `T₂(k)⟦X⟧ ≅ T₂(k⟦X⟧)` are not.  With `S = k[X]` (resp. `k⟦X⟧`) and
`x = !![0, 1; 0, X]`, the left annihilator `L` of `x` contains `ℓ = !![-X, 1; 0, 0]`.  If `L` were
essential in a summand `T e` (`e² = e`), write `M = e` as a matrix: its diagonal entries are `0`
or `1` (`S` a domain).  `ℓ = c e` forces `M₀₀ ≠ 0`, so `M₀₀ = 1`; if `M₁₁ = 0` then
`(c e)₀₁ = -X M₀₁ = 1` makes `X` a unit; if `M₁₁ = 1` then `M = 1` and `L` would be essential in
all of `T`, but `L ∩ T·!![0, 0; 0, 1] = 0`.  Dung–Huynh–Smith–Wisbauer, *Extending Modules*,
Pitman RN Math. **313** (1994).

The engine `not_P_110_of_hom` works through an injective ring hom `ψ : A → M₂(S)` with
upper triangular image, so no `T₂(k)[X] ≅ T₂(k[X])` isomorphism is needed. -/

namespace DartLean

universe u

namespace UTNotCS

open Matrix

variable {A : Type*} [Ring A] {S : Type*} [CommRing S] [IsDomain S]

theorem not_P_110_of_hom (ψ : A →+* Matrix (Fin 2) (Fin 2) S) (hψ : Function.Injective ψ)
    (hup : ∀ a, ψ a 1 0 = 0) (t : S) (ht0 : t ≠ 0) (htu : ¬ IsUnit t) (x ℓ g : A)
    (hx : ψ x = Matrix.of ![![0, 1], ![0, t]]) (hℓ : ψ ℓ = Matrix.of ![![-t, 1], ![0, 0]])
    (hg : ψ g = Matrix.of ![![0, 0], ![0, 1]]) : ¬ P_110.left A := by
  intro h
  have hinj0 : ∀ a, ψ a = 0 → a = 0 := fun a ha => hψ (by rw [ha, map_zero])
  have hℓL : ℓ ∈ leftAnnihilator ({x} : Set A) := by
    rw [mem_leftAnnihilator_singleton]
    apply hinj0
    rw [map_mul, hℓ, hx]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hℓ0 : ℓ ≠ 0 := fun h0 => by
    have := congrFun (congrFun hℓ 0) 1
    rw [h0, map_zero] at this
    simp at this
  have hLne : leftAnnihilator ({x} : Set A) ≠ ⊥ := fun h0 => hℓ0 (by
    rw [h0] at hℓL; exact (Submodule.mem_bot _).mp hℓL)
  obtain ⟨D, ⟨D', hcompl⟩, hess⟩ := h _ hLne
  obtain ⟨E, hE, hspan⟩ := (P7.isCompl_iff_eq_span D).mp ⟨D', hcompl⟩
  set M := ψ E with hM
  have hMM : M * M = M := by rw [hM, ← map_mul, hE.eq]
  have hM10 : M 1 0 = 0 := hup E
  have e00 : M 0 0 * M 0 0 = M 0 0 := by
    have := congrFun (congrFun hMM 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hM10] using this
  have e11 : M 1 1 * M 1 1 = M 1 1 := by
    have := congrFun (congrFun hMM 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hM10] using this
  have e01 : M 0 0 * M 0 1 + M 0 1 * M 1 1 = M 0 1 := by
    have := congrFun (congrFun hMM 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hM10] using this
  -- `ℓ = c E`
  have hℓD : ℓ ∈ D := hess.le hℓL
  rw [hspan] at hℓD
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hℓD
  have hcM : ψ c * M = Matrix.of ![![-t, 1], ![0, 0]] := by rw [hM, ← map_mul, hc, hℓ]
  have c00 : ψ c 0 0 * M 0 0 = -t := by
    have := congrFun (congrFun hcM 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hM10] using this
  have c01 : ψ c 0 0 * M 0 1 + ψ c 0 1 * M 1 1 = 1 := by
    have := congrFun (congrFun hcM 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hM00 : M 0 0 = 1 := by
    rcases (IsIdempotentElem.iff_eq_zero_or_one).mp e00 with h0 | h1
    · rw [h0, mul_zero] at c00; exact absurd (neg_eq_zero.mp c00.symm) ht0
    · exact h1
  rcases (IsIdempotentElem.iff_eq_zero_or_one).mp e11 with h0 | h1
  · -- `M₁₁ = 0`: `X` becomes a unit
    rw [h0, mul_zero, add_zero] at c01
    rw [hM00, mul_one] at c00
    rw [c00] at c01
    exact htu (IsUnit.of_mul_eq_one (-M 0 1) (by rw [← c01]; ring))
  · -- `M₁₁ = 1`: `E = 1`, so `L` is essential in `A`
    have hM01 : M 0 1 = 0 := by
      rw [hM00, h1, one_mul, mul_one] at e01
      simpa using e01
    have hE1 : E = 1 := hψ (by
      rw [← hM, map_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, hM01, hM10, h1])
    have hDtop : D = ⊤ := by rw [hspan, hE1, Ideal.span_singleton_one]
    have hg0 : g ≠ 0 := fun h0 => by
      have := congrFun (congrFun hg 1) 1
      rw [h0, map_zero] at this
      simp at this
    have hKne : Ideal.span ({g} : Set A) ≠ ⊥ := fun h0 => hg0 (by
      have hmem := Ideal.mem_span_singleton_self g
      rw [h0] at hmem; exact (Submodule.mem_bot _).mp hmem)
    have := hess.2 _ (hDtop ▸ le_top) hKne
    obtain ⟨Z, ⟨hZL, hZK⟩, hZ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hZK
    have hZL : a * g * x = 0 := by simpa using hZL
    have hψZ := congrArg ψ hZL
    rw [map_mul, map_mul, hg, hx, map_zero] at hψZ
    have a01 : ψ a 0 1 * t = 0 := by
      have := congrFun (congrFun hψZ 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have a11 : ψ a 1 1 * t = 0 := by
      have := congrFun (congrFun hψZ 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have a01' := (mul_eq_zero.mp a01).resolve_right ht0
    have a11' := (mul_eq_zero.mp a11).resolve_right ht0
    apply hZ0
    apply hinj0
    rw [map_mul, hg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a01', a11']

/-! ### `T₂(K)[X]` and `T₂(K)⟦X⟧` -/

section Instances

open UpperTri

variable (K : Type) [CommRing K] [IsDomain K]

/-- The matrix units of `T₂(K)` used below. -/
def e00 : UT 2 K := ⟨Matrix.single 0 0 1, single_mem_UT (by decide) 1⟩
def e01 : UT 2 K := ⟨Matrix.single 0 1 1, single_mem_UT (by decide) 1⟩
def e11 : UT 2 K := ⟨Matrix.single 1 1 1, single_mem_UT (by decide) 1⟩

omit [IsDomain K] in
theorem UT_one_zero (M : UT 2 K) : (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 :=
  M.property 1 0 (by decide)

/-- `T₂(K)[X] → M₂(K[X])`. -/
noncomputable def psiPoly : Polynomial (UT 2 K) →+* Matrix (Fin 2) (Fin 2) (Polynomial K) :=
  (matPolyEquiv (R := K) (n := Fin 2)).symm.toRingEquiv.toRingHom.comp
    (Polynomial.mapRingHom (UT 2 K).subtype)

omit [IsDomain K] in
theorem psiPoly_coeff (p : Polynomial (UT 2 K)) (i j : Fin 2) (k : ℕ) :
    (psiPoly K p i j).coeff k = ((p.coeff k : UT 2 K) : Matrix (Fin 2) (Fin 2) K) i j := by
  simp [psiPoly, matPolyEquiv_symm_apply_coeff, Polynomial.coeff_map]

omit [IsDomain K] in
theorem psiPoly_injective : Function.Injective (psiPoly K) := fun p q h => by
  ext k i j
  have := congrArg (fun M => (M i j).coeff k) h
  simpa [psiPoly_coeff] using this

theorem not_P_110_left_polynomial_UT : ¬ P_110.left (Polynomial (UT 2 K)) := by
  refine not_P_110_of_hom (psiPoly K) (psiPoly_injective K)
    (fun a => AddMonoidAlgebra.ext <| Finsupp.ext fun k => by rw [psiPoly_coeff, UT_one_zero, Polynomial.coeff_zero])
    Polynomial.X Polynomial.X_ne_zero ?_
    (Polynomial.C (e01 K) + Polynomial.C (e11 K) * Polynomial.X)
    (Polynomial.C (e01 K) - Polynomial.C (e00 K) * Polynomial.X) (Polynomial.C (e11 K)) ?_ ?_ ?_
  · intro hu
    have := Polynomial.degree_eq_zero_of_isUnit hu
    rw [Polynomial.degree_X] at this
    exact one_ne_zero this
  all_goals
    ext i j k
    rw [psiPoly_coeff]
    fin_cases i <;> fin_cases j <;>
      simp [e00, e01, e11, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one] <;>
      split_ifs <;> simp_all

/-- `T₂(K)⟦X⟧ → M₂(K⟦X⟧)`. -/
noncomputable def psiPS : PowerSeries (UT 2 K) →+* Matrix (Fin 2) (Fin 2) (PowerSeries K) :=
  (matrixPowerSeriesRingEquiv (Fin 2) K).symm.toRingHom.comp
    (PowerSeries.map (UT 2 K).subtype)

omit [IsDomain K] in
theorem psiPS_coeff (p : PowerSeries (UT 2 K)) (i j : Fin 2) (k : ℕ) :
    PowerSeries.coeff k (psiPS K p i j) =
      ((PowerSeries.coeff k p : UT 2 K) : Matrix (Fin 2) (Fin 2) K) i j := by
  change PowerSeries.coeff k (PowerSeries.mk fun n =>
    PowerSeries.coeff n (PowerSeries.map (UT 2 K).subtype p) i j) = _
  simp [PowerSeries.coeff_map]

omit [IsDomain K] in
theorem psiPS_injective : Function.Injective (psiPS K) := fun p q h => by
  ext k i j
  have := congrArg (fun M => PowerSeries.coeff k (M i j)) h
  simpa [psiPS_coeff] using this

theorem not_P_110_left_powerSeries_UT : ¬ P_110.left (PowerSeries (UT 2 K)) := by
  refine not_P_110_of_hom (psiPS K) (psiPS_injective K)
    (fun a => PowerSeries.ext fun k => by rw [psiPS_coeff, UT_one_zero, map_zero])
    PowerSeries.X PowerSeries.X_ne_zero ?_
    (PowerSeries.C (e01 K) + PowerSeries.C (e11 K) * PowerSeries.X)
    (PowerSeries.C (e01 K) - PowerSeries.C (e00 K) * PowerSeries.X) (PowerSeries.C (e11 K))
    ?_ ?_ ?_
  · intro hu
    have := hu.map (PowerSeries.constantCoeff (R := K))
    simp at this
  all_goals
    ext i j k
    rw [psiPS_coeff]
    fin_cases i <;> fin_cases j <;>
      simp [e00, e01, e11, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_one,
        PowerSeries.coeff_C_mul] <;> split_ifs <;> simp_all

end Instances

end UTNotCS

end DartLean
