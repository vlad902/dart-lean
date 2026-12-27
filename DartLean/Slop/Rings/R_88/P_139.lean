module

public import DartLean.Slop.CommutativeAlgebra.CuspNotIntegrallyClosed
public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.Rings.R_88.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000088 × PROP_000139` (universally Japanese): **lacks**

`R = ℝ[x₀, x₁, …]` maps onto `T = ℝ[s_j², s_j³ : j ∈ ℕ] ⊆ ℝ[s₀, s₁, …]`
(`x_{2j} ↦ s_j²`, `x_{2j+1} ↦ s_j³`), a finite-type `R`-algebra and a domain.  `T` is not even
N-1: for `0 ≠ a ∈ T` pick `s_i` not occurring in `a`; the cusp `p = s_i³`, `q = s_i²` has
`a p ∉ T q`, since `a p = r q` would give `r = a s_i`, which has a monomial using `s_i` to the
first power, while no element of `T` does (`noExpOne`).  So
`not_moduleFinite_integralClosure_of_forall_cusp` applies. -/

namespace R_88

/-- Polynomials no monomial of which uses any variable to the first power. -/
def noExpOne : Subalgebra ℝ (MvPolynomial ℕ ℝ) where
  carrier := {f | ∀ m ∈ f.support, ∀ i, m i ≠ 1}
  mul_mem' := by
    intro f g hf hg m hm i
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
    have h1 := hf a ha i
    have h2 := hg b hb i
    simp only [add_apply]
    omega
  add_mem' := by
    intro f g hf hg m hm i
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
    · exact hf m h i
    · exact hg m h i
  algebraMap_mem' := by
    intro r m hm i
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    have hm0 : m = 0 := by by_contra h; rw [ite_eq_right h] at hm; exact hm rfl
    simp [hm0]

theorem X_pow_mem_noExpOne (i : ℕ) {k : ℕ} (hk : k ≠ 1) :
    (X i : MvPolynomial ℕ ℝ) ^ k ∈ noExpOne := by
  intro m hm j
  rw [MvPolynomial.X_pow_eq_monomial] at hm
  have hm' : m = Finsupp.single i k := by
    simpa using MvPolynomial.support_monomial_subset hm
  subst hm'
  by_cases hij : j = i
  · subst hij; simpa using hk
  · simp [Ne.symm hij]

/-- The generators `x_{2j} ↦ s_j²`, `x_{2j+1} ↦ s_j³`. -/
noncomputable def gen (n : ℕ) : MvPolynomial ℕ ℝ :=
  if n % 2 = 0 then X (n / 2) ^ 2 else X (n / 2) ^ 3

/-- The surjection `ℝ[x] → T`. -/
noncomputable def toT : MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial ℕ ℝ := aeval gen

/-- `T = ℝ[s_j², s_j³]`. -/
noncomputable abbrev T : Subalgebra ℝ (MvPolynomial ℕ ℝ) := toT.range

theorem T_le_noExpOne : T ≤ noExpOne := by
  rw [T, toT, ← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
  rintro _ ⟨n, rfl⟩
  unfold gen
  split_ifs
  · exact X_pow_mem_noExpOne _ (by norm_num)
  · exact X_pow_mem_noExpOne _ (by norm_num)

theorem X_sq_mem (i : ℕ) : (X i : MvPolynomial ℕ ℝ) ^ 2 ∈ T :=
  ⟨X (2 * i), by simp [toT, gen]⟩

theorem X_cu_mem (i : ℕ) : (X i : MvPolynomial ℕ ℝ) ^ 3 ∈ T :=
  ⟨X (2 * i + 1), by
    change aeval gen (X (2 * i + 1)) = X i ^ 3
    rw [aeval_X, gen]
    split_ifs with h
    · omega
    · congr 2
      omega⟩

/-- The cusp condition on `T`. -/
theorem cusp (a : T) (ha : a ≠ 0) :
    ∃ p q : T, q ≠ 0 ∧ p ^ 2 = q ^ 3 ∧ ∀ r : T, a * p ≠ r * q := by
  classical
  set i : ℕ := (a : MvPolynomial ℕ ℝ).vars.sup id + 1
  have hi : i ∉ (a : MvPolynomial ℕ ℝ).vars := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  refine ⟨⟨_, X_cu_mem i⟩, ⟨_, X_sq_mem i⟩, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero] at this
    exact pow_ne_zero 2 (X_ne_zero i) this
  · apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    ring
  · intro r hr
    have hr' := congrArg Subtype.val hr
    simp only [MulMemClass.coe_mul] at hr'
    have hcancel : (a : MvPolynomial ℕ ℝ) * (X i : MvPolynomial ℕ ℝ) = (r : MvPolynomial ℕ ℝ) := by
      refine mul_right_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℝ) i)) ?_
      rw [← hr']
      ring
    have ha0 : (a : MvPolynomial ℕ ℝ) ≠ 0 := fun h => ha (Subtype.ext h)
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr ha0
    have hmi : m i = 0 := by
      by_contra h
      exact hi ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h⟩)
    have hmem : m + Finsupp.single i 1 ∈ (r : MvPolynomial ℕ ℝ).support := by
      rw [← hcancel, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X]
      exact MvPolynomial.mem_support_iff.mp hm
    exact T_le_noExpOne r.property _ hmem i (by simp [hmi])

theorem not_moduleFinite : ¬ Module.Finite T (integralClosure T (FractionRing T)) :=
  not_moduleFinite_integralClosure_of_forall_cusp T cusp

end R_88

/-- **`RING_000088` is not universally Japanese.** -/
@[dart_ring_property]
theorem not_P_139_R_88 : ¬ P_139 R_88 := by
  rintro ⟨_, hJ⟩
  let f : R_88 →+* R_88.T := R_88.toT.rangeRestrict.toRingHom
  have hf : Function.Surjective f := R_88.toT.rangeRestrict_surjective
  let : Algebra R_88 R_88.T := f.toAlgebra
  have hJT := hJ R_88.T (RingHom.FiniteType.of_surjective f hf) inferInstance
  exact R_88.not_moduleFinite (hJT (FractionRing R_88.T) inferInstance)

end DartLean
