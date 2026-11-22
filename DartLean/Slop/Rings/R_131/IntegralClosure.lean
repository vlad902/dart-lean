module

public import DartLean.Slop.CommutativeAlgebra.CuspNotIntegrallyClosed
public import DartLean.Slop.Rings.R_131.KrullDim

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_131

/-! # The missing normalization `xᵢ = xᵢ³ / xᵢ²` of `R_131`

Everything DART records about `RING_000131` beyond Noetherianity and dimension comes from a
single fact:

> `xᵢ = xᵢ³/xᵢ² ∈ Frac(R_131)` is integral over `R_131` (it is a square root of `xᵢ² ∈ R_131`)
> but it does **not** lie in `R_131`, nor in any of the localizations `(R_131)_{𝔮ᵢ}`.

The `∉` half is the whole content, and it is a statement about exponents in `ℚ[{xⱼ}]`.  If
`xᵢ³ · u = xᵢ² · t` with `t, u ∈ T` then, cancelling `xᵢ²` in the domain `ℚ[{xⱼ}]`,
`t = xᵢ · u`; if moreover `xᵢ ∤ u` then `u` has a monomial `m` with `mᵢ = 0`, so `t` has the
monomial `m + eᵢ`, whose `xᵢ`-exponent is exactly `1` — impossible for an element of
`T = noExpOne` (`T_131_le_noExpOne`).  That is `Xcu_mul_ne_Xsq_mul`, and both `¬ P_137` (N-1)
and `¬ P_142` (J-0) are corollaries of it.

Note how little is needed: no identification of the full integral closure of `R_131` with
`ℚ[{xᵢ}]` (DART's stated reason), and no local structure theory. -/

/-! ### The exponent lemma -/

/-- **The core fact.**  In `T = ℚ[{xⱼ², xⱼ³}]`, the equation `xᵢ³ · u = xᵢ² · t` has no solution
with `xᵢ ∤ u`: it would force `t = xᵢ · u`, which has a monomial of `xᵢ`-exponent `1`. -/
theorem Xcu_mul_ne_Xsq_mul {i : ℕ} {t u : T131sub} (hu : u ∉ p131 i) :
    Xcu i * u ≠ Xsq i * t := by
  intro h
  have hP : (X i : MvPolynomial ℕ ℚ) ^ 3 * (u : MvPolynomial ℕ ℚ)
      = (X i : MvPolynomial ℕ ℚ) ^ 2 * (t : MvPolynomial ℕ ℚ) := by
    have h' := congrArg (Subtype.val (p := fun x => x ∈ T131sub)) h
    simpa using h'
  have hne : ((X i : MvPolynomial ℕ ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (MvPolynomial.X_ne_zero (R := ℚ) (s := i))
  have hcancel : (X i : MvPolynomial ℕ ℚ) * (u : MvPolynomial ℕ ℚ) = (t : MvPolynomial ℕ ℚ) := by
    refine mul_left_cancel₀ hne ?_
    rw [← hP]; ring
  rw [mem_p131, X_dvd_iff_support] at hu
  push Not at hu
  obtain ⟨m, hm, hmi⟩ := hu
  have hmi0 : m i = 0 := by omega
  have hco : (t : MvPolynomial ℕ ℚ).coeff (Finsupp.single i 1 + m) ≠ 0 := by
    rw [← hcancel, MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hm
  have hbad := T_131_le_noExpOne t.property (Finsupp.single i 1 + m)
    (MvPolynomial.mem_support_iff.mpr hco) i
  rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_left rfl, hmi0] at hbad
  omega

/-- `xᵢ² ≠ 0` in `T`. -/
theorem Xsq_ne_zero (i : ℕ) : Xsq i ≠ 0 := by
  intro h
  have h' : ((X i : MvPolynomial ℕ ℚ)) ^ 2 = 0 := by
    rw [← coe_Xsq i, h]; rfl
  exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (R := ℚ) (s := i)) h'

/-- `(xᵢ³)² = (xᵢ²)³` — the cusp relation. -/
theorem Xcu_sq_eq (i : ℕ) : (Xcu i) ^ 2 = (Xsq i) ^ 3 := by
  apply Subtype.ext
  push_cast
  rw [coe_Xcu, coe_Xsq]
  ring

/-- A nonzero element of `T` avoids some `pᵢ`: only finitely many variables divide it. -/
theorem exists_notMem_p131 {α : T131sub} (h0 : α ≠ 0) : ∃ i : ℕ, α ∉ p131 i := by
  classical
  have hα : (α : MvPolynomial ℕ ℚ) ≠ 0 := fun hc => h0 (Subtype.ext hc)
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (Avars (α : MvPolynomial ℕ ℚ))
  exact ⟨i, fun hc => hi ((mem_Avars hα).mpr (mem_p131.mp hc))⟩

/-! ### Transfer to `R_131 = T_S` -/

instance isDomain_localization_S131 : IsDomain (Localization S_131) := R_131_isDomain

theorem algebraMap_injective :
    Function.Injective (algebraMap T131sub (Localization S_131)) := by
  intro a b hab
  exact IsLocalization.injective (Localization S_131) S_131_le_nonZeroDivisors hab

/-- The image of `xᵢ²` in `R_131`. -/
noncomputable def xsq (i : ℕ) : Localization S_131 :=
  algebraMap T131sub (Localization S_131) (Xsq i)

/-- The image of `xᵢ³` in `R_131`. -/
noncomputable def xcu (i : ℕ) : Localization S_131 :=
  algebraMap T131sub (Localization S_131) (Xcu i)

theorem xsq_ne_zero (i : ℕ) : xsq i ≠ 0 := by
  intro h
  refine Xsq_ne_zero i (algebraMap_injective ?_)
  rw [map_zero]
  exact h

theorem xcu_sq_eq (i : ℕ) : (xcu i) ^ 2 = (xsq i) ^ 3 := by
  rw [xcu, xsq, ← map_pow, ← map_pow, Xcu_sq_eq]

/-- The `R_131`-level form of `Xcu_mul_ne_Xsq_mul`. -/
theorem key {i : ℕ} {t u : T131sub} (hu : u ∉ p131 i) :
    xcu i * algebraMap T131sub (Localization S_131) u
      ≠ xsq i * algebraMap T131sub (Localization S_131) t := by
  intro h
  rw [xcu, xsq, ← map_mul, ← map_mul] at h
  exact Xcu_mul_ne_Xsq_mul hu (algebraMap_injective h)

/-- Every element of `R_131` has a numerator in `T`, nonzero when the element is. -/
theorem exists_num (a : Localization S_131) :
    ∃ (α : T131sub) (s : S_131),
      a * algebraMap T131sub (Localization S_131) (s : T131sub)
        = algebraMap T131sub (Localization S_131) α := by
  obtain ⟨x, hx⟩ := IsLocalization.surj (M := S_131) (S := Localization S_131) a
  exact ⟨x.1, x.2, hx⟩

theorem num_ne_zero {a : Localization S_131} (ha : a ≠ 0) {α : T131sub} {s : S_131}
    (h : a * algebraMap T131sub (Localization S_131) (s : T131sub)
      = algebraMap T131sub (Localization S_131) α) : α ≠ 0 := by
  intro h0
  subst h0
  rw [map_zero] at h
  have hu : IsUnit (algebraMap T131sub (Localization S_131) (s : T131sub)) :=
    IsLocalization.map_units (Localization S_131) s
  exact ha (hu.mul_left_eq_zero.mp h)

/-- **`xᵢ³ / xᵢ² ∉ R_131` for a suitable `i`.**  Given any nonzero `a ∈ R_131`, there is an index
`i` such that `a·xᵢ³ = r·xᵢ²` has no solution `r ∈ R_131`.  (Taking `a = 1` gives
`xᵢ ∉ R_131`; the general `a` is the "common denominator" version needed for N-1.) -/
theorem exists_forall_mul_xcu_ne {a : Localization S_131} (ha : a ≠ 0) :
    ∃ i : ℕ, ∀ r : Localization S_131, a * xcu i ≠ r * xsq i := by
  obtain ⟨α, s, hs⟩ := exists_num a
  have hα : α ≠ 0 := num_ne_zero ha hs
  obtain ⟨i, hi⟩ := exists_notMem_p131 hα
  refine ⟨i, fun r hr => ?_⟩
  obtain ⟨ρ, s', hs'⟩ := exists_num r
  have hi' : α * (s' : T131sub) ∉ p131 i := by
    intro hc
    rcases (p131_isPrime i).mem_or_mem hc with h | h
    · exact hi h
    · exact s'.property i (mem_p131.mp h)
  refine key (t := ρ * (s : T131sub)) hi' ?_
  have := congrArg (fun z => z * (algebraMap T131sub (Localization S_131) (s : T131sub)
    * algebraMap T131sub (Localization S_131) (s' : T131sub))) hr
  simp only [map_mul]
  calc xcu i * (algebraMap T131sub (Localization S_131) α
        * algebraMap T131sub (Localization S_131) (s' : T131sub))
      = (a * algebraMap T131sub (Localization S_131) (s : T131sub)) * xcu i
        * algebraMap T131sub (Localization S_131) (s' : T131sub) := by rw [hs]; ring
    _ = (a * xcu i) * (algebraMap T131sub (Localization S_131) (s : T131sub)
        * algebraMap T131sub (Localization S_131) (s' : T131sub)) := by ring
    _ = (r * xsq i) * (algebraMap T131sub (Localization S_131) (s : T131sub)
        * algebraMap T131sub (Localization S_131) (s' : T131sub)) := by rw [hr]
    _ = (r * algebraMap T131sub (Localization S_131) (s' : T131sub)) * xsq i
        * algebraMap T131sub (Localization S_131) (s : T131sub) := by ring
    _ = xsq i * (algebraMap T131sub (Localization S_131) ρ
        * algebraMap T131sub (Localization S_131) (s : T131sub)) := by rw [hs']; ring

/-! ### The closed points `𝔮ᵢ` and their singularity -/

/-- The maximal ideal `𝔮ᵢ = pᵢ·R_131` of `R_131`. -/
noncomputable def Q131 (i : ℕ) : Ideal (Localization S_131) :=
  Ideal.map (algebraMap T131sub (Localization S_131)) (p131 i)

instance Q131_isPrime (i : ℕ) : (Q131 i).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint S_131 _ (p131 i) (p131_isPrime i) (disjoint_S_p131 i)

theorem comap_Q131 (i : ℕ) :
    Ideal.comap (algebraMap T131sub (Localization S_131)) (Q131 i) = p131 i :=
  IsLocalization.under_map_of_isPrime_disjoint S_131 _ (p131_isPrime i) (disjoint_S_p131 i)

theorem algebraMap_notMem_Q131 {i : ℕ} {α : T131sub} (h : α ∉ p131 i) :
    algebraMap T131sub (Localization S_131) α ∉ Q131 i := fun hc =>
  h (by rw [← comap_Q131 i]; exact hc)

theorem primeCompl_le_nonZeroDivisors (i : ℕ) :
    (Q131 i).primeCompl ≤ nonZeroDivisors (Localization S_131) := by
  intro x hx
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h
  exact hx (h ▸ (Q131 i).zero_mem)

theorem algebraMapAtPrime_injective (i : ℕ) :
    Function.Injective
      (algebraMap (Localization S_131) (Localization.AtPrime (Q131 i))) := by
  intro a b hab
  exact IsLocalization.injective (Localization.AtPrime (Q131 i))
    (primeCompl_le_nonZeroDivisors i) hab

instance isDomain_atPrime (i : ℕ) : IsDomain (Localization.AtPrime (Q131 i)) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (primeCompl_le_nonZeroDivisors i)

/-- **Every closed point of `Spec R_131` is a singular point.**  `(R_131)_{𝔮ᵢ}` contains the cusp
`(xᵢ²)³ = (xᵢ³)²` with `xᵢ³/xᵢ² ∉ (R_131)_{𝔮ᵢ}`, so it is not integrally closed, so it is not a
regular local ring. -/
theorem not_isRegularLocalRing_atPrime (i : ℕ) :
    ¬ IsRegularLocalRing (Localization.AtPrime (Q131 i)) := by
  refine not_isRegularLocalRing_of_cusp
    (a := algebraMap (Localization S_131) (Localization.AtPrime (Q131 i)) (xsq i))
    (b := algebraMap (Localization S_131) (Localization.AtPrime (Q131 i)) (xcu i)) ?_ ?_ ?_
  · intro h
    exact xsq_ne_zero i (algebraMapAtPrime_injective i (by rw [h, map_zero]))
  · rw [← map_pow, ← map_pow, xcu_sq_eq]
  · intro y hy
    obtain ⟨x, hx⟩ := IsLocalization.surj (M := (Q131 i).primeCompl)
      (S := Localization.AtPrime (Q131 i)) y
    obtain ⟨r, c⟩ := x
    -- `r · xᵢ² = xᵢ³ · c` in `R_131`
    have hRc : r * xsq i = xcu i * (c : Localization S_131) := by
      refine algebraMapAtPrime_injective i ?_
      simp only [map_mul]
      set f := algebraMap (Localization S_131) (Localization.AtPrime (Q131 i)) with hfdef
      calc f r * f (xsq i) = (y * f (c : Localization S_131)) * f (xsq i) := by rw [hx]
        _ = (y * f (xsq i)) * f (c : Localization S_131) := by ring
        _ = f (xcu i) * f (c : Localization S_131) := by rw [hy]
    -- lift numerators
    obtain ⟨ρ, s, hs⟩ := exists_num r
    obtain ⟨γ, s', hs'⟩ := exists_num (c : Localization S_131)
    have hγ : γ ∉ p131 i := by
      intro hc
      refine c.property ?_
      have : (c : Localization S_131) * algebraMap T131sub (Localization S_131) (s' : T131sub)
          ∈ Q131 i := by
        rw [hs']; exact Ideal.mem_map_of_mem _ hc
      rcases (Q131_isPrime i).mem_or_mem this with h | h
      · exact h
      · exact absurd h (algebraMap_notMem_Q131 (fun hcc => s'.property i (mem_p131.mp hcc)))
    have hγs : γ * (s : T131sub) ∉ p131 i := by
      intro hc
      rcases (p131_isPrime i).mem_or_mem hc with h | h
      · exact hγ h
      · exact s.property i (mem_p131.mp h)
    refine key (t := ρ * (s' : T131sub)) hγs ?_
    simp only [map_mul]
    calc xcu i * (algebraMap T131sub (Localization S_131) γ
          * algebraMap T131sub (Localization S_131) (s : T131sub))
        = (xcu i * ((c : Localization S_131)
            * algebraMap T131sub (Localization S_131) (s' : T131sub)))
          * algebraMap T131sub (Localization S_131) (s : T131sub) := by rw [hs']; ring
      _ = (r * xsq i) * (algebraMap T131sub (Localization S_131) (s' : T131sub)
            * algebraMap T131sub (Localization S_131) (s : T131sub)) := by rw [hRc]; ring
      _ = (r * algebraMap T131sub (Localization S_131) (s : T131sub)) * xsq i
            * algebraMap T131sub (Localization S_131) (s' : T131sub) := by ring
      _ = xsq i * (algebraMap T131sub (Localization S_131) ρ
            * algebraMap T131sub (Localization S_131) (s' : T131sub)) := by rw [hs]; ring

end R_131

end DartLean
