module

public import DartLean.Slop.Rings.R_75.Def
public import DartLean.Ring
public import Mathlib.RingTheory.Jacobson.Ideal

@[expose] public section

open Cardinal Quaternion

namespace DartLean

@[dart_ring_fact]
theorem R_75_units_eq :
    units R_75 = {1, -1, R_75_qI, -R_75_qI, R_75_qJ, -R_75_qJ, R_75_qK, -R_75_qK} := by
  dsimp [units, R_75]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact R_75_normSq_one_iff x ((R_75_isUnit_iff_normSq x).mp hx)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [R_75_isUnit_iff_normSq] <;> decide

/-- The Jacobson radical of `ℍ[ℤ]` is `{0}`. No reduction mod `p` is needed: if `x` is in the
radical then `y * x + 1` is (left) invertible for every `y`, hence has `normSq = 1` by
multiplicativity of `normSq` (as in `R_75_isUnit_iff_normSq`). Taking `y = 1` and `y = -1` gives
`normSq x ± 2 * x.re = 0`, whence `x.re = 0` and `normSq x = 0`, i.e. `x = 0`. -/
@[dart_ring_fact]
theorem R_75_jacobson_eq : Ring.jacobson R_75 = ⊥ := by
  dsimp [R_75]
  rw [← Ideal.jacobson_bot]
  ext x
  simp only [Submodule.mem_bot]
  refine ⟨fun hx => ?_, fun hx => hx ▸ Submodule.zero_mem _⟩
  -- every `y * x + 1` has a left inverse, so its norm is a nonnegative divisor of `1`
  have key : ∀ y : Quaternion ℤ, normSq (y * x + 1) = 1 := by
    intro y
    obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.1 hx y
    rw [Ideal.mem_bot, sub_eq_zero] at hz
    have hz' : z * (y * x + 1) = 1 := by rw [mul_add, mul_one, ← mul_assoc]; exact hz
    have h1 : normSq z * normSq (y * x + 1) = 1 := by rw [← map_mul, hz']; simp
    exact Int.eq_one_of_dvd_one normSq_nonneg ⟨normSq z, by rw [mul_comm]; exact h1.symm⟩
  have h1 := key 1
  have h2 := key (-1)
  rw [normSq_def'] at h1 h2
  simp only [Int.reduceNeg, one_mul, re_add, re_one, imI_add, imI_one, add_zero, imJ_add, imJ_one,
    imK_add, imK_one, neg_mul, re_neg, imI_neg, even_two, Even.neg_pow, imJ_neg, imK_neg] at h1 h2
  have hre : x.re = 0 := by nlinarith
  rw [hre] at h1
  have hI : x.imI = 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have hJ : x.imJ = 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have hK : x.imK = 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  simp [Quaternion.ext_iff, hre, hI, hJ, hK]

@[dart_ring_fact]
theorem R_75_zeroDivisors_eq : zeroDivisors R_75 = {0} := by
  dsimp [R_75, zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_75_idempotents_eq : idempotents R_75 = {0, 1} := by
  dsimp [R_75, idempotents]
  ext x
  simp [IsIdempotentElem.iff_eq_zero_or_one]

@[dart_ring_fact]
theorem R_75_nilpotents_eq : nilpotents R_75 = {0} := by
  dsimp [R_75, nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

end DartLean
