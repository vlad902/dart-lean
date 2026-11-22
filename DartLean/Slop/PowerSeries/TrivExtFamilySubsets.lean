module

public import DartLean.Slop.PowerSeries.LeftSkewPowerSeries
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace DartLean

/-! # Units of left-coefficient skew power series

`LeftSkewPowerSeries.isUnit_iff_isUnit_coeff_zero`: `f ∈ A[[x; α]]` is a unit iff its constant
coefficient is a unit of `A`.  A right inverse is built coefficient by coefficient:
`g_n = f₀⁻¹ (δ_{n0} - ∑_{j<n} f_{n-j} α^{n-j}(g_j))`. -/

namespace LeftSkewPowerSeries

variable {A : Type*} [Ring A] {α : A →+* A}

/-- The stage-`m` approximation of the right inverse (correct in the slots `< m`). -/
noncomputable def rinvStage (f : ℕ → A) (α : A →+* A) (a : A) : ℕ → ℕ → A
  | 0 => fun _ => 0
  | m + 1 => Function.update (rinvStage f α a m) m
      (a * ((if m = 0 then 1 else 0) -
        ∑ j ∈ Finset.range m, f (m - j) * (⇑α)^[m - j] (rinvStage f α a m j)))

/-- The coefficients of the right inverse. -/
noncomputable def rinvCoeff (f : ℕ → A) (α : A →+* A) (a : A) (k : ℕ) : A :=
  rinvStage f α a (k + 1) k

theorem rinvStage_eq (f : ℕ → A) (a : A) : ∀ m k, k < m → rinvStage f α a m k = rinvCoeff f α a k
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | m + 1, k, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hk | rfl
    · rw [rinvStage, Function.update_of_ne hk.ne, rinvStage_eq f a m k hk]
    · rfl

theorem rinvCoeff_eq (f : ℕ → A) (a : A) (n : ℕ) :
    rinvCoeff f α a n = a * ((if n = 0 then 1 else 0) -
      ∑ j ∈ Finset.range n, f (n - j) * (⇑α)^[n - j] (rinvCoeff f α a j)) := by
  rw [rinvCoeff, rinvStage, Function.update_self]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [rinvStage_eq f a n j (Finset.mem_range.mp hj)]

theorem exists_mul_eq_one {f : LeftSkewPowerSeries A α} {a : A} (ha : f.coeff 0 * a = 1) :
    ∃ g : LeftSkewPowerSeries A α, f * g = 1 ∧ g.coeff 0 = a := by
  refine ⟨⟨rinvCoeff f.coeff α a⟩, ?_, ?_⟩
  · ext n
    rw [coeff_mul, coeff_one, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j i => f.coeff i * (⇑α)^[i] (rinvCoeff f.coeff α a j)) n, Finset.sum_range_succ]
    simp only [Nat.sub_self, Function.iterate_zero, id]
    rw [rinvCoeff_eq f.coeff a n, ← mul_assoc, ha, one_mul, add_sub_cancel]
  · change rinvCoeff f.coeff α a 0 = a
    rw [rinvCoeff_eq]
    simp

/-- **A left skew power series is a unit iff its constant coefficient is.** -/
theorem isUnit_iff_isUnit_coeff_zero {f : LeftSkewPowerSeries A α} :
    IsUnit f ↔ IsUnit (f.coeff 0) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨(u : LeftSkewPowerSeries A α).coeff 0, (↑u⁻¹ : LeftSkewPowerSeries A α).coeff 0,
      ?_, ?_⟩, rfl⟩
    · rw [← coeff_zero_mul, u.mul_inv]; simp
    · rw [← coeff_zero_mul, u.inv_mul]; simp
  · rintro ⟨u, hu⟩
    obtain ⟨g, hfg, hg0⟩ := exists_mul_eq_one (f := f) (a := ↑u⁻¹) (by rw [← hu, u.mul_inv])
    obtain ⟨k, hgk, -⟩ := exists_mul_eq_one (f := g) (a := ↑u) (by rw [hg0, u.inv_mul])
    have hfk : f = k := by
      calc f = f * (g * k) := by rw [hgk, mul_one]
        _ = k := by rw [← mul_assoc, hfg, one_mul]
    subst hfk
    exact ⟨⟨f, g, hfg, hgk⟩, rfl⟩

end LeftSkewPowerSeries

open Matrix in
/-- **A nilpotent `2 × 2` matrix over a division ring squares to zero**: it acts on row vectors
`D²` as a nilpotent endomorphism of a 2-dimensional left vector space, so its square vanishes
(`Module.End.ker_pow_le_ker_pow_finrank`). -/
theorem matrix_fin_two_sq_eq_zero_of_isNilpotent {D : Type*} [DivisionRing D]
    {N : Matrix (Fin 2) (Fin 2) D} (h : IsNilpotent N) : N ^ 2 = 0 := by
  let f : Module.End D (Fin 2 → D) :=
    { toFun := fun v => v ᵥ* N
      map_add' := fun v w => by simp [Matrix.add_vecMul]
      map_smul' := fun c v => by simp [Matrix.smul_vecMul] }
  have hpow : ∀ k (v : Fin 2 → D), (f ^ k) v = v ᵥ* N ^ k := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ']
      change (v ᵥ* N) ᵥ* N ^ k = _
      rw [Matrix.vecMul_vecMul]
  obtain ⟨k, hk⟩ := h
  have hker := Module.End.ker_pow_le_ker_pow_finrank f k
  rw [Module.finrank_fin_fun] at hker
  have hv : ∀ v : Fin 2 → D, v ᵥ* N ^ 2 = 0 := fun v => by
    have : v ∈ LinearMap.ker (f ^ k) := by
      rw [LinearMap.mem_ker, hpow, hk]; simp
    have := LinearMap.mem_ker.mp (hker this)
    rwa [hpow] at this
  ext i j
  have := congrFun (hv (Pi.single i 1)) j
  simpa [Matrix.single_vecMul] using this

end DartLean
