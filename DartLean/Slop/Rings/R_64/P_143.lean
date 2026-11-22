module

public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import DartLean.Slop.Rings.R_64.P_23
public import DartLean.Slop.Regular.StableRange
public import Mathlib.Tactic.Linter.Style

@[expose] public section

open PowerSeries IsLocalRing

namespace DartLean

/-! # `RING_000064` is a complete local ring (`PROP_000143`, **has**)

`R_64 = ℚ[[x², x³]] ⊆ ℚ⟦x⟧` is local with maximal ideal `𝔪 = (x², x³)`, and the `𝔪`-adic
filtration is cofinal with the `x`-adic one restricted to `R_64`:

  `𝔪ⁿ = {f ∈ R_64 : x^{2n} ∣ f}`  (for `n ≥ 1`).

`⊆` is immediate (`𝔪 ⊆ {x² ∣ ·}`).  For `⊇`, write `f = x^{2n}·p` and split
`p = p₀ + p₁x + x²q`, giving

  `f = (x²)ⁿ·p₀ + (x²)^{n−1}·x³·p₁ + (x²)ⁿ·(x²q)`,

each summand visibly in `𝔪ⁿ` (and `p₀`, `p₁`, `x²q` all lie in `R_64`).  Hausdorffness and
precompleteness then reduce to the corresponding statements for coefficients of power series:
`⋂ₙ x^{2n}ℚ⟦x⟧ = 0`, and a coefficientwise limit `L` of a Cauchy sequence stays in `R_64`
because its linear coefficient is that of `f₂`, hence `0`.

Packaged through `P_143_of_isAdicComplete` from `CompleteLocalDVR.lean`. -/

instance R_64_isLocalRing : IsLocalRing R_64 := p₂₃_iff_isLocalRing.mp P_23_R_64

/-- `x²` and `x³`, the two generators of the maximal ideal. -/
noncomputable def u2_64 : R_64 := ⟨(X : PowerSeries ℚ) ^ 2, X_pow_mem_R_64 (by omega)⟩
noncomputable def u3_64 : R_64 := ⟨(X : PowerSeries ℚ) ^ 3, X_pow_mem_R_64 (by omega)⟩

theorem mem_maximalIdeal_R_64_iff {f : R_64} :
    f ∈ maximalIdeal R_64 ↔ (X : PowerSeries ℚ) ^ 2 ∣ (f : PowerSeries ℚ) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro hnu k hk
    interval_cases k
    · by_contra hc
      exact hnu (isUnit_of_constantCoeff_ne_zero (by simpa using hc))
    · exact mem_R_64.mp f.property
  · intro hco hu
    have h0 : PowerSeries.constantCoeff (f : PowerSeries ℚ) = 0 := by
      simpa using hco 0 (by omega)
    have hu' : IsUnit ((f : PowerSeries ℚ)) := hu.map (Subalgebra.val R_64)
    rw [PowerSeries.isUnit_iff_constantCoeff, h0] at hu'
    simp at hu'

theorem u2_64_mem : u2_64 ∈ maximalIdeal R_64 :=
  mem_maximalIdeal_R_64_iff.mpr (dvd_refl _)

theorem u3_64_mem : u3_64 ∈ maximalIdeal R_64 := by
  refine mem_maximalIdeal_R_64_iff.mpr ⟨(X : PowerSeries ℚ), ?_⟩
  change (X : PowerSeries ℚ) ^ 3 = (X : PowerSeries ℚ) ^ 2 * X
  ring

/-- `𝔪ⁿ ⊆ {f : x^{2n} ∣ f}`. -/
theorem X_pow_dvd_of_mem_pow_maximalIdeal :
    ∀ (n : ℕ) {g : R_64}, g ∈ (maximalIdeal R_64) ^ n →
      (X : PowerSeries ℚ) ^ (2 * n) ∣ (g : PowerSeries ℚ)
  | 0, g, _ => by simp
  | (n + 1), g, hg => by
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro a ha b hb
      obtain ⟨p, hp⟩ := X_pow_dvd_of_mem_pow_maximalIdeal n ha
      obtain ⟨q, hq⟩ := mem_maximalIdeal_R_64_iff.mp hb
      refine ⟨p * q, ?_⟩
      change (a : PowerSeries ℚ) * (b : PowerSeries ℚ) = _
      rw [hp, hq, show 2 * (n + 1) = 2 * n + 2 by ring]
      ring
    · intro x y hx hy
      have : ((x + y : R_64) : PowerSeries ℚ) = (x : PowerSeries ℚ) + (y : PowerSeries ℚ) := rfl
      rw [this]
      exact dvd_add hx hy

/-- `{f ∈ R_64 : x^{2n} ∣ f} ⊆ 𝔪ⁿ`. -/
theorem mem_pow_maximalIdeal_of_X_pow_dvd (n : ℕ) {g : R_64}
    (h : (X : PowerSeries ℚ) ^ (2 * n) ∣ (g : PowerSeries ℚ)) :
    g ∈ (maximalIdeal R_64) ^ n := by
  rcases n with - | k
  · simp
  obtain ⟨p, hp⟩ := h
  set p0 : ℚ := PowerSeries.constantCoeff p with hp0
  set p1 : ℚ := PowerSeries.coeff 1 p with hp1
  set q : PowerSeries ℚ := PowerSeries.mk (fun j => PowerSeries.coeff (j + 2) p) with hq
  have hsplit0 : (X : PowerSeries ℚ) ^ 2 * q
      = p - PowerSeries.C p0 - PowerSeries.C p1 * X := by
    ext m
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, hq,
      PowerSeries.coeff_mk]
    rcases m with _ | m
    · simp [hp0]
    rcases m with _ | m
    · simp [hp1]
    · rw [ite_eq_left (by omega : 2 ≤ m + 1 + 1), ite_eq_right (by omega : ¬ (m + 1 + 1 = 0)),
        ite_eq_right (by omega : ¬ (m + 1 + 1 = 1))]
      rw [show m + 1 + 1 - 2 + 2 = m + 1 + 1 by omega]
      ring
  have hsplit : p = PowerSeries.C p0 + PowerSeries.C p1 * X + X ^ 2 * q := by
    rw [hsplit0]; ring
  have hCa : (PowerSeries.C p0 : PowerSeries ℚ) ∈ R_64 := by simp [mem_R_64]
  have hCb : (PowerSeries.C p1 : PowerSeries ℚ) ∈ R_64 := by simp [mem_R_64]
  have hCc : ((X : PowerSeries ℚ) ^ 2 * q) ∈ R_64 := by
    rw [mem_R_64, PowerSeries.coeff_X_pow_mul']
    simp
  set a : R_64 := ⟨PowerSeries.C p0, hCa⟩ with ha
  set b : R_64 := ⟨PowerSeries.C p1, hCb⟩ with hb
  set c : R_64 := ⟨(X : PowerSeries ℚ) ^ 2 * q, hCc⟩ with hc
  have hval : g = u2_64 ^ (k + 1) * a + u2_64 ^ k * u3_64 * b + u2_64 ^ (k + 1) * c := by
    apply Subtype.ext
    show (g : PowerSeries ℚ) = _
    have e1 : ((u2_64 ^ (k + 1) * a : R_64) : PowerSeries ℚ)
        = (X : PowerSeries ℚ) ^ (2 * (k + 1)) * PowerSeries.C p0 := by
      change ((X : PowerSeries ℚ) ^ 2) ^ (k + 1) * _ = _
      rw [← pow_mul]
    have e2 : ((u2_64 ^ k * u3_64 * b : R_64) : PowerSeries ℚ)
        = (X : PowerSeries ℚ) ^ (2 * (k + 1)) * (PowerSeries.C p1 * X) := by
      change ((X : PowerSeries ℚ) ^ 2) ^ k * (X : PowerSeries ℚ) ^ 3 * _ = _
      rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring]
      ring
    have e3 : ((u2_64 ^ (k + 1) * c : R_64) : PowerSeries ℚ)
        = (X : PowerSeries ℚ) ^ (2 * (k + 1)) * ((X : PowerSeries ℚ) ^ 2 * q) := by
      change ((X : PowerSeries ℚ) ^ 2) ^ (k + 1) * _ = _
      rw [← pow_mul]
    change (g : PowerSeries ℚ)
      = ((u2_64 ^ (k + 1) * a : R_64) : PowerSeries ℚ)
        + ((u2_64 ^ k * u3_64 * b : R_64) : PowerSeries ℚ)
        + ((u2_64 ^ (k + 1) * c : R_64) : PowerSeries ℚ)
    rw [e1, e2, e3, hp, hsplit]
    ring
  rw [hval]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow u2_64_mem (k + 1))
  · refine Ideal.mul_mem_right _ _ ?_
    have : u2_64 ^ k * u3_64 ∈ (maximalIdeal R_64) ^ k * (maximalIdeal R_64) :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow u2_64_mem k) u3_64_mem
    rwa [← pow_succ] at this
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow u2_64_mem (k + 1))

private theorem smul_top_eq (n : ℕ) :
    ((maximalIdeal R_64) ^ n • (⊤ : Submodule R_64 R_64)) = (maximalIdeal R_64) ^ n := by
  simp only [smul_eq_mul, ← Ideal.one_eq_top, mul_one]

instance R_64_isHausdorff : IsHausdorff (maximalIdeal R_64) R_64 := by
  refine ⟨fun g hg => ?_⟩
  apply Subtype.ext
  ext k
  have hk : (X : PowerSeries ℚ) ^ (2 * (k + 1)) ∣ (g : PowerSeries ℚ) := by
    refine X_pow_dvd_of_mem_pow_maximalIdeal (k + 1) ?_
    have := hg (k + 1)
    rw [SModEq.sub_mem, smul_top_eq] at this
    simpa using this
  rw [PowerSeries.X_pow_dvd_iff] at hk
  simpa using hk k (by omega)

instance R_64_isPrecomplete : IsPrecomplete (maximalIdeal R_64) R_64 := by
  refine ⟨fun f hf => ?_⟩
  -- coefficientwise agreement
  have hagree : ∀ (m n : ℕ), m ≤ n → ∀ j < 2 * m,
      PowerSeries.coeff j ((f m : R_64) : PowerSeries ℚ)
        = PowerSeries.coeff j ((f n : R_64) : PowerSeries ℚ) := by
    intro m n hmn j hj
    have h := hf hmn
    rw [SModEq.sub_mem, smul_top_eq] at h
    have hd := X_pow_dvd_of_mem_pow_maximalIdeal m h
    rw [PowerSeries.X_pow_dvd_iff] at hd
    have := hd j hj
    have hsub : ((f m - f n : R_64) : PowerSeries ℚ)
        = ((f m : R_64) : PowerSeries ℚ) - ((f n : R_64) : PowerSeries ℚ) := rfl
    rw [hsub, map_sub, sub_eq_zero] at this
    exact this
  set L : PowerSeries ℚ := PowerSeries.mk (fun j => PowerSeries.coeff j ((f (j + 1) : R_64) :
    PowerSeries ℚ)) with hL
  have hLcoeff : ∀ (j n : ℕ), j < 2 * n → PowerSeries.coeff j L
      = PowerSeries.coeff j ((f n : R_64) : PowerSeries ℚ) := by
    intro j n hjn
    rw [hL, PowerSeries.coeff_mk]
    rcases le_total (j + 1) n with h | h
    · exact hagree (j + 1) n h j (by omega)
    · exact (hagree n (j + 1) h j hjn).symm
  have hLmem : L ∈ R_64 := by
    rw [mem_R_64, hLcoeff 1 1 (by omega)]
    exact mem_R_64.mp (f 1).property
  refine ⟨⟨L, hLmem⟩, fun n => ?_⟩
  rw [SModEq.sub_mem, smul_top_eq]
  refine mem_pow_maximalIdeal_of_X_pow_dvd n ?_
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  have hsub : ((f n - ⟨L, hLmem⟩ : R_64) : PowerSeries ℚ)
      = ((f n : R_64) : PowerSeries ℚ) - L := rfl
  rw [hsub, map_sub, sub_eq_zero]
  exact (hLcoeff j n hj).symm

instance R_64_isAdicComplete : IsAdicComplete (maximalIdeal R_64) R_64 := ⟨⟩

/-- DART records `RING_000064 × PROP_000143` ("complete local") as **has**. -/
@[dart_ring_property]
theorem P_143_R_64 : P_143 R_64 := P_143_of_isAdicComplete R_64

end DartLean
