module

public import DartLean.Slop.Regular.GoodearlBergman

@[expose] public section

namespace DartLean

universe u

/-! # The centre of Goodearl–Bergman's `R = R₁ ∩ R₂` is `F`

The rank-one maps `singleCoeff c d : x ↦ x_d tᶜ` lie in `R = R₁ ∩ R₂` whenever `c`, `d` have the
same sign (both `< 0`: inside `V`; both `≥ 0`: inside `T`), with `ψ = 0`.  An element `z ∈ R`
commuting with all of them is a scalar:

* commuting with `singleCoeff i i` makes `z tⁱ = μᵢ tⁱ`, and with `singleCoeff i j` makes `μᵢ = μⱼ`
  for `i`, `j` of the same sign — so `z` is `μ⁻` on `V` and `μ⁺` on the powers `tⁱ`, `i ≥ 0`;
* `z ∈ R₂` (`z = a` on `tⁿT`, `(z - a)K ⊆ t⁻ⁿT`) forces `a = μ⁺` and then, on `t^{-n-1}`, `μ⁻ = μ⁺`;
* finally `(z x)ᵢ tⁱ = singleCoeff i i (z x) = z (xᵢ tⁱ) = μ xᵢ tⁱ`.

`center_eq_smul` packages this; it gives "directly irreducible" and "Z(R) = F". -/

namespace GoodearlBergman

variable {F : Type u} [Field F]

/-- `singleCoeff c d ∈ R` when `c`, `d` have the same sign. -/
theorem singleCoeff_mem_Rsub {c d : ℤ} (h : (c < 0 ∧ d < 0) ∨ (0 ≤ c ∧ 0 ≤ d)) :
    singleCoeff F c d ∈ Rsub F := by
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, 0, max 1 (max (d + 1) (-c)), ?_, fun y hy => ?_,
    fun y => ?_⟩
  · rw [singleCoeff_apply, mem_V_iff]
    intro i hi
    rcases h with ⟨hc, -⟩ | ⟨-, hd⟩
    · rw [HahnSeries.coeff_single_of_ne (by omega)]
    · rw [(mem_V_iff.mp hy) d hd, HahnSeries.single_eq_zero, HahnSeries.coeff_zero]
  · rw [singleCoeff_apply, mem_Tge]
    intro i hi
    rcases h with ⟨-, hd⟩ | ⟨hc, -⟩
    · rw [hy d hd, HahnSeries.single_eq_zero, HahnSeries.coeff_zero]
    · rw [HahnSeries.coeff_single_of_ne (by omega)]
  · omega
  · rw [singleCoeff_apply, hy d (by omega), HahnSeries.single_eq_zero, zero_mul]
  · rw [singleCoeff_apply, zero_mul, sub_zero, mem_Tge]
    intro i hi
    rw [HahnSeries.coeff_single_of_ne (by omega)]

theorem singleCoeff_single (c d : ℤ) (r : F) :
    singleCoeff F c d (HahnSeries.single d r) = HahnSeries.single c r := by
  rw [singleCoeff_apply, HahnSeries.coeff_single_same]

/-- The matrix-unit law for the rank-one maps `x ↦ x_d tᶜ`. -/
theorem singleCoeff_mul (c d c' d' : ℤ) :
    singleCoeff F c d * singleCoeff F c' d' = if d = c' then singleCoeff F c d' else 0 := by
  refine LinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, singleCoeff_apply, singleCoeff_apply]
  by_cases h : d = c'
  · subst h
    rw [HahnSeries.coeff_single_same, ite_eq_left rfl, singleCoeff_apply]
  · rw [HahnSeries.coeff_single_of_ne h, HahnSeries.single_eq_zero, ite_eq_right h,
      LinearMap.zero_apply]

/-- **An element of `R` commuting with the same-sign rank-one maps is a scalar.** -/
theorem eq_smul_of_commute {z : E F} (hz : z ∈ Rsub F)
    (hc : ∀ c d : ℤ, (c < 0 ∧ d < 0) ∨ (0 ≤ c ∧ 0 ≤ d) →
      z * singleCoeff F c d = singleCoeff F c d * z) :
    ∃ μ : F, ∀ x : K F, z x = μ • x := by
  have hsame : ∀ i : ℤ, (i < 0 ∧ i < 0) ∨ (0 ≤ i ∧ 0 ≤ i) := fun i => by omega
  -- `z tⁱ = μᵢ tⁱ`
  set μ : ℤ → F := fun i => (z (HahnSeries.single i 1)).coeff i with hμ
  have hdiag : ∀ i j : ℤ, (i < 0 ∧ j < 0) ∨ (0 ≤ i ∧ 0 ≤ j) →
      z (HahnSeries.single i 1) = HahnSeries.single i (μ j) := by
    intro i j hij
    have := LinearMap.congr_fun (hc i j hij) (HahnSeries.single j 1)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, singleCoeff_single, singleCoeff_apply] at this
    exact this
  have hμeq : ∀ i j : ℤ, (i < 0 ∧ j < 0) ∨ (0 ≤ i ∧ 0 ≤ j) → μ i = μ j := by
    intro i j hij
    have h1 := hdiag i i (hsame i)
    have h2 := hdiag i j hij
    rw [h1] at h2
    exact HahnSeries.single_injective i h2
  -- use `z ∈ R₂`
  obtain ⟨a, n, hn, hzn, hzr⟩ := hz.2
  have hpos : z (HahnSeries.single n 1) = a * HahnSeries.single n 1 :=
    hzn _ (single_mem_Tge n)
  rw [hdiag n 0 (Or.inr ⟨hn.le, le_rfl⟩)] at hpos
  have ha : a = HahnSeries.single 0 (μ 0) := by
    have := congrArg (· * HahnSeries.single (-n) (1 : F)) hpos
    simp only [HahnSeries.single_mul_single, mul_assoc, mul_one, add_neg_cancel] at this
    rw [show HahnSeries.single (0 : ℤ) (1 : F) = (1 : K F) from rfl, mul_one] at this
    exact this.symm
  have hneg := hzr (HahnSeries.single (-n - 1) 1)
  rw [hdiag (-n - 1) (-1) (Or.inl ⟨by omega, by omega⟩), ha, HahnSeries.single_mul_single,
    zero_add, mul_one, ← HahnSeries.single_sub, mem_Tge] at hneg
  have hμμ : μ (-1) = μ 0 := by
    have := hneg (-n - 1) (by omega)
    rw [HahnSeries.coeff_single_same, sub_eq_zero] at this
    exact this
  have hall : ∀ i : ℤ, z (HahnSeries.single i 1) = HahnSeries.single i (μ 0) := by
    intro i
    by_cases hi : i < 0
    · rw [hdiag i (-1) (Or.inl ⟨hi, by omega⟩), hμμ]
    · exact hdiag i 0 (Or.inr ⟨by omega, le_rfl⟩)
  refine ⟨μ 0, fun x => ?_⟩
  apply HahnSeries.coeff_inj.mp
  funext i
  have := LinearMap.congr_fun (hc i i (hsame i)) x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, singleCoeff_apply, singleCoeff_apply,
    DartLean.GoodearlBergman.single_eq_coeff_smul_single_one i (x.coeff i), map_smul, hall i] at this
  have h2 := congrArg (fun s : K F => s.coeff i) this
  simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single_same, smul_eq_mul] at h2
  rw [HahnSeries.coeff_smul, smul_eq_mul, ← h2, mul_comm]

/-- **The centre of `R` is `F`**: a central element of `R = R₁ ∩ R₂` is a scalar. -/
theorem eq_smul_of_mem_center {z : Rsub F} (hz : z ∈ Set.center (Rsub F)) :
    ∃ μ : F, ∀ x : K F, (z : E F) x = μ • x := by
  refine eq_smul_of_commute z.property fun c d hcd => ?_
  have := (Semigroup.mem_center_iff.mp hz) ⟨_, singleCoeff_mem_Rsub hcd⟩
  exact (congrArg Subtype.val this).symm

end GoodearlBergman

end DartLean
