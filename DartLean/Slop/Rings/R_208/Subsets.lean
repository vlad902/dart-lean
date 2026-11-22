module

public import DartLean.Slop.Rings.R_208.Components
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Products.PiChainConditions

@[expose] public section

open MvPolynomial

namespace DartLean

@[dart_ring_fact]
theorem R_208_nilpotents_eq : nilpotents R_208 = {0} := by
  dsimp [nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

@[dart_ring_fact]
theorem R_208_jacobson_eq : Ring.jacobson R_208 = ⊥ := by
  change Ring.jacobson (∀ n : ℕ, Factor208 (n + 1)) = ⊥
  rw [PiIdeal.jacobson_pi]
  simp only [factor208_jacobson_eq]
  exact PiIdeal.pi_bot

@[dart_ring_fact]
theorem R_208_singularIdeal_eq : singularIdeal R_208 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_208_isLeftNonsingular

@[dart_ring_fact]
theorem R_208_singularIdeal_op_eq : singularIdeal R_208ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp
    (isLeftNonsingular_of_isReduced inferInstance)

/-- The units of a factor `Rₙ = ℚ[x, y₁, …, yₙ]/(xyᵢ)` are the nonzero scalars: a unit is
constant on both components (`𝔸ⁿ` and `𝔸¹`), with the common value at the origin. -/
theorem R_208.isUnit_iff_eq_κ {n : ℕ} (r : Factor208 n) :
    IsUnit r ↔ ∃ c : ℚ, c ≠ 0 ∧ r = R_208.κ n c := by
  constructor
  · intro hr
    refine ⟨R_208.ev0 n r, (hr.map (R_208.ev0 n)).ne_zero, R_208.eq_κ_of ?_ ?_⟩
    · obtain ⟨a, -, ha⟩ := (isUnit_iff_eq_C_of_isReduced (P := R_208.phiA n r)).mp
        (hr.map (R_208.phiA n))
      rw [ha, ← R_208.constantCoeff_phiA, ha, constantCoeff_C]
    · obtain ⟨b, -, hb⟩ := Polynomial.isUnit_iff.mp (hr.map (R_208.phiB n))
      have hev : R_208.ev0 n r = Polynomial.eval 0 (R_208.phiB n r) := rfl
      rw [hev, ← hb, Polynomial.eval_C]
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map (R_208.κ n)

/-- The units of `∏ Rₙ` are the sequences of nonzero scalars. -/
theorem R_208_mem_units_iff (x : R_208) :
    x ∈ units R_208 ↔ ∀ n, ∃ c : ℚ, c ≠ 0 ∧ x n = R_208.κ (n + 1) c := by
  change IsUnit (x : ∀ n : ℕ, Factor208 (n + 1)) ↔ _
  rw [Pi.isUnit_iff]
  exact forall_congr' fun n => R_208.isUnit_iff_eq_κ (x n)

/-- `units R_208` as a set (`R_208_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_208_units_eq :
    (units R_208 : Set R_208) = {x : R_208 | ∀ n, ∃ c : ℚ, c ≠ 0 ∧ x n = R_208.κ (n + 1) c} :=
  Set.ext fun y => R_208_mem_units_iff (x := y)

/-- **Idempotents** of `∏ Rₙ`: the `0/1`-sequences (every factor `Rₙ` is connected). -/
theorem R_208_mem_idempotents_iff (e : R_208) :
    e ∈ idempotents R_208 ↔ ∀ n, e n = 0 ∨ e n = 1 := by
  change IsIdempotentElem e ↔ _
  constructor
  · intro he n
    exact R_208.idem_eq_zero_or_one (show IsIdempotentElem (e n) from congrFun he n)
  · intro h
    funext n
    change e n * e n = e n
    rcases h n with h | h <;> rw [h] <;> simp

/-- `idempotents R_208` as a set (`R_208_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_208_idempotents_eq :
    (idempotents R_208 : Set R_208) = {e : R_208 | ∀ n, e n = 0 ∨ e n = 1} :=
  Set.ext fun y => R_208_mem_idempotents_iff (e := y)

/-- The zero divisors of a factor `Rₙ = ℚ[x, y₁, …, yₙ]/(xyᵢ)` (`n ≥ 1`): the union of its two
minimal primes `(x)` (`φA r = 0`) and `(y₁, …, yₙ)` (`φB r = 0`). -/
theorem R_208.exists_mul_eq_zero_iff {n : ℕ} (r : Factor208 (n + 1)) :
    (∃ g : Factor208 (n + 1), g ≠ 0 ∧ g * r = 0) ↔
      R_208.phiA (n + 1) r = 0 ∨ R_208.phiB (n + 1) r = 0 := by
  constructor
  · rintro ⟨g, hg, hgr⟩
    by_contra h
    push Not at h
    refine hg (R_208.eq_zero_of_phi ?_ ?_)
    · have := congrArg (R_208.phiA (n + 1)) hgr
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.mp this).resolve_right h.1
    · have := congrArg (R_208.phiB (n + 1)) hgr
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.mp this).resolve_right h.2
  · rintro (h | h)
    · refine ⟨R_208.yy 0, fun h0 => ?_, R_208.eq_zero_of_phi (by simp [h]) (by simp)⟩
      have := congrArg (R_208.phiA (n + 1)) h0
      rw [R_208.phiA_yy, map_zero] at this
      exact MvPolynomial.X_ne_zero _ this
    · refine ⟨R_208.xx (n + 1), fun h0 => ?_, R_208.eq_zero_of_phi (by simp) (by simp [h])⟩
      have := congrArg (R_208.phiB (n + 1)) h0
      rw [R_208.phiB_xx, map_zero] at this
      exact Polynomial.X_ne_zero this

/-- **Zero divisors** of `∏ Rₙ`: the sequences with some coordinate in `(x)` or in
`(y₁, …, yₙ)`. -/
theorem R_208_mem_zeroDivisors_iff (r : R_208) :
    r ∈ zeroDivisors R_208 ↔
      ∃ n, R_208.phiA (n + 1) (r n) = 0 ∨ R_208.phiB (n + 1) (r n) = 0 := by
  classical
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyr⟩
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hy
    exact ⟨n, (R_208.exists_mul_eq_zero_iff (r n)).mp ⟨y n, hn, congrFun hyr n⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨g, hg, hgr⟩ := (R_208.exists_mul_eq_zero_iff (r n)).mpr hn
    refine ⟨(Pi.single n g : ∀ m : ℕ, Factor208 (m + 1)), fun h => hg ?_, ?_⟩
    · have := congrFun h n
      simp only [Pi.single_eq_same] at this
      exact this
    · funext m
      change (Pi.single n g : ∀ m : ℕ, Factor208 (m + 1)) m * r m = 0
      by_cases hm : m = n
      · subst hm; simpa using hgr
      · simp [hm]

/-- `zeroDivisors R_208` as a set (`R_208_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_208_zeroDivisors_eq :
    (zeroDivisors R_208 : Set R_208) =
      {r : R_208 | ∃ n, R_208.phiA (n + 1) (r n) = 0 ∨ R_208.phiB (n + 1) (r n) = 0} :=
  Set.ext fun y => R_208_mem_zeroDivisors_iff (r := y)

end DartLean
