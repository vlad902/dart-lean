module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_64.Def
public import DartLean.Slop.Rings.R_176.Def
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

namespace DartLean

open EndFinsupp Polynomial

namespace RR_142

/-! ### The upper triangular Toeplitz representation of `ℚ⟦X⟧` on `ℕ →₀ ℚ`

`f = ∑ aₖ Xᵏ` acts by the upper triangular Toeplitz matrix `(a_{j-i})_{i ≤ j}`: the basis vector
`eⱼ` goes to `∑_{k ≤ j} aₖ e_{j-k}`. We realize it as `eⱼ ↦ (trunc_{j+1} f)(N) eⱼ` with `N` the
down-shift `eⱼ ↦ e_{j-1}`, `e₀ ↦ 0`, so that multiplicativity reduces to that of `aeval N` and
`trunc_n (trunc_n f · trunc_n g) = trunc_n (f g)`. -/

/-- The down-shift `N : e₀ ↦ 0, eⱼ₊₁ ↦ eⱼ`. -/
noncomputable def N : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun n : ℕ => if n = 0 then 0 else Finsupp.single (n - 1) (1 : ℚ)

theorem N_single (j : ℕ) (c : ℚ) :
    N (Finsupp.single j c) = if j = 0 then 0 else Finsupp.single (j - 1) c := by
  rw [N, Finsupp.linearCombination_single]
  split_ifs <;> simp

theorem N_pow_single (k j : ℕ) (c : ℚ) :
    (N ^ k) (Finsupp.single j c) = if k ≤ j then Finsupp.single (j - k) c else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, N_single]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [ite_eq_right hj, ih]
      by_cases hk : k ≤ j - 1
      · rw [ite_eq_left hk, ite_eq_left (by omega), show j - 1 - k = j - (k + 1) by omega]
      · rw [ite_eq_right hk, ite_eq_right (by omega)]

/-- Vectors supported in `{0, …, J}`. -/
abbrev W (J : ℕ) : Submodule ℚ (ℕ →₀ ℚ) := Finsupp.supported ℚ ℚ (Set.Iic J)

theorem single_mem_W {j J : ℕ} (h : j ≤ J) (c : ℚ) : Finsupp.single j c ∈ W J :=
  Finsupp.single_mem_supported ℚ c (Set.mem_Iic.mpr h)

theorem eqOn_W (φ ψ : Module.End ℚ (ℕ →₀ ℚ)) (J : ℕ)
    (h : ∀ j ≤ J, φ (Finsupp.single j 1) = ψ (Finsupp.single j 1)) :
    ∀ v ∈ W J, φ v = ψ v := by
  have hle : W J ≤ LinearMap.ker (φ - ψ) := by
    rw [W, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp [LinearMap.mem_ker, h j hj]
  intro v hv
  simpa [sub_eq_zero] using hle hv

theorem ext_single {φ ψ : Module.End ℚ (ℕ →₀ ℚ)}
    (h : ∀ j, φ (Finsupp.single j 1) = ψ (Finsupp.single j 1)) : φ = ψ :=
  Finsupp.lhom_ext' fun j => LinearMap.ext_ring (by simpa using h j)

theorem aeval_single_mem (p : ℚ[X]) (j : ℕ) (c : ℚ) : aeval N p (Finsupp.single j c) ∈ W j := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [LinearMap.smul_apply, N_pow_single]
  split_ifs
  · exact Submodule.smul_mem _ _ (single_mem_W (Nat.sub_le j k) c)
  · exact Submodule.smul_mem _ _ (Submodule.zero_mem _)

/-- `p(N)` on `{0, …, J}` only depends on the coefficients of `p` of degree `≤ J`. -/
theorem aeval_eq (p q : ℚ[X]) (J : ℕ) (h : ∀ k ≤ J, p.coeff k = q.coeff k) :
    ∀ v ∈ W J, aeval N p v = aeval N q v := by
  refine eqOn_W _ _ J fun j hj => ?_
  obtain ⟨r, hr⟩ : X ^ (j + 1) ∣ p - q :=
    X_pow_dvd_iff.mpr fun d hd => by rw [coeff_sub, h d (by omega), sub_self]
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, hr, mul_comm, map_mul,
    mul_apply_eq_comp, map_pow, aeval_X, N_pow_single, ite_eq_right (by omega), map_zero]

/-- The Toeplitz operator of `f`. -/
noncomputable def T (f : PowerSeries ℚ) : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun j => aeval N (PowerSeries.trunc (j + 1) f) (Finsupp.single j 1)

theorem T_single (f : PowerSeries ℚ) (j : ℕ) :
    T f (Finsupp.single j 1) = aeval N (PowerSeries.trunc (j + 1) f) (Finsupp.single j 1) := by
  rw [T, Finsupp.linearCombination_single, one_smul]

theorem T_eq (f : PowerSeries ℚ) (J : ℕ) :
    ∀ v ∈ W J, T f v = aeval N (PowerSeries.trunc (J + 1) f) v :=
  eqOn_W _ _ J fun j hj => by
    rw [T_single]
    exact aeval_eq _ _ j (fun k hk => by
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left (by omega),
        ite_eq_left (by omega)]) _ (single_mem_W le_rfl 1)

theorem T_single_zero (f : PowerSeries ℚ) (j : ℕ) :
    T f (Finsupp.single j 1) 0 = PowerSeries.coeff j f := by
  rw [T_single, aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt f j), LinearMap.sum_apply,
    Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp [PowerSeries.coeff_trunc, N_pow_single]
  · intro k hk hkj
    rw [LinearMap.smul_apply, N_pow_single, Finset.mem_range] at *
    rw [ite_eq_left (by omega), Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right (by omega), smul_zero]
  · intro h; exact absurd (Finset.self_mem_range_succ j) h

/-- **The Toeplitz representation** `ℚ⟦X⟧ →+* End ℚ (ℕ →₀ ℚ)`. -/
noncomputable def toeplitz : PowerSeries ℚ →+* Module.End ℚ (ℕ →₀ ℚ) where
  toFun := T
  map_one' := ext_single fun j => by rw [T_single, PowerSeries.trunc_one, map_one]
  map_mul' f g := ext_single fun j => by
    rw [mul_apply_eq_comp, T_single g, T_eq f j _ (aeval_single_mem _ j 1),
      ← mul_apply_eq_comp, ← map_mul, T_single, ← PowerSeries.trunc_trunc_mul_trunc,
      ← Polynomial.coe_mul]
    exact aeval_eq _ _ j (fun k hk => by
      rw [PowerSeries.coeff_trunc, ite_eq_left (by omega), Polynomial.coeff_coe]) _
      (single_mem_W le_rfl 1)
  map_zero' := ext_single fun j => by rw [T_single, map_zero, map_zero]
  map_add' f g := ext_single fun j => by
    rw [T_single, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, T_single, T_single]

theorem toeplitz_apply (f : PowerSeries ℚ) : toeplitz f = T f := rfl

theorem toeplitz_injective : Function.Injective toeplitz := fun f g h =>
  PowerSeries.ext fun j => by rw [← T_single_zero, ← T_single_zero, ← toeplitz_apply, h,
    toeplitz_apply]

theorem toeplitz_mem (f : PowerSeries ℚ) : toeplitz f ∈ R_176Sub := by
  intro i j hji
  rw [entry_def, toeplitz_apply, T_single]
  exact (Finsupp.mem_supported' ℚ _).mp (aeval_single_mem _ j 1) i (by simpa using hji)

/-- The Toeplitz representation, landing in `T_ω(ℚ)`. -/
noncomputable def toR176 : PowerSeries ℚ →+* R_176 :=
  toeplitz.codRestrict R_176Sub.toSubring toeplitz_mem

theorem toR176_injective : Function.Injective toR176 := fun _ _ h =>
  toeplitz_injective (congrArg Subtype.val h)

end RR_142

/-- `RINGRELATION_000142`: `RING_000064` (`ℚ[[x²,x³]]`) `SUBRING_OF` `RING_000176` (`T_ω(ℚ)`).
All of `ℚ⟦x⟧` embeds in `T_ω(ℚ)` as the upper triangular Toeplitz matrices `(a_{j-i})_{i ≤ j}`
(`RR_142.toR176`); restrict to `R_64 ⊆ ℚ⟦x⟧`. -/
@[dart_ring_rel]
theorem RR_142 : SubringOf R_64 R_176 :=
  ⟨RR_142.toR176.comp (R_64.val : R_64 →ₐ[ℚ] PowerSeries ℚ).toRingHom,
    RR_142.toR176_injective.comp Subtype.val_injective⟩

end DartLean
