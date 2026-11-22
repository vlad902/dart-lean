module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Tactic.IntervalCases
public import DartLean.Attributes
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

open Cardinal Quaternion

namespace DartLean

/-- `ℍ[ℤ]`, the Lipschitz quaternions. -/
@[implicit_reducible]
def R_75 := Quaternion ℤ

instance : Ring R_75 := by unfold R_75; infer_instance

/-- `ℍ[R]` is a domain for any `[NoZeroDivisors R] [CharZero R]` (via the multiplicativity of
`normSq`); `ℤ` satisfies both, so this is immediate. -/
instance : IsDomain R_75 := by unfold R_75; infer_instance

-- `ringKrullDim` needs `[CommSemiring R]`: `ℍ[ℤ]` is genuinely noncommutative
-- (`i * j = k ≠ -k = j * i`, see `not_P_1_R_75`), so it has no such instance and this dimension
-- fact is not statable here.

/-- The unit quaternion `i`. -/
def R_75_qI : Quaternion ℤ := ⟨0, 1, 0, 0⟩
/-- The unit quaternion `j`. -/
def R_75_qJ : Quaternion ℤ := ⟨0, 0, 1, 0⟩
/-- The unit quaternion `k`. -/
def R_75_qK : Quaternion ℤ := ⟨0, 0, 0, 1⟩

/-- `i` as a unit of `ℍ[ℤ]` (`i * (-i) = -(i*i) = -(-1) = 1`). -/
def R_75_uI : (Quaternion ℤ)ˣ := ⟨R_75_qI, -R_75_qI, rfl, rfl⟩
/-- `j` as a unit of `ℍ[ℤ]`. -/
def R_75_uJ : (Quaternion ℤ)ˣ := ⟨R_75_qJ, -R_75_qJ, rfl, rfl⟩
/-- `k` as a unit of `ℍ[ℤ]`. -/
def R_75_uK : (Quaternion ℤ)ˣ := ⟨R_75_qK, -R_75_qK, rfl, rfl⟩

theorem R_75_isUnit_iff_normSq (x : Quaternion ℤ) : IsUnit x ↔ normSq x = 1 := by
  constructor
  · intro hx
    obtain ⟨y, hxy⟩ := hx.exists_right_inv
    have h1 : normSq x * normSq y = 1 := by rw [← map_mul, hxy]; simp
    have hnn : 0 ≤ normSq x := normSq_nonneg
    exact Int.eq_one_of_dvd_one hnn ⟨normSq y, h1.symm⟩
  · intro h
    exact ⟨⟨x, star x, by rw [self_mul_star, h]; norm_cast, by rw [star_mul_self, h]; norm_cast⟩,
      rfl⟩

/-- A quaternion of norm `1` (equivalently: a unit, by `R_75_isUnit_iff_normSq`) has integer
components `re, imI, imJ, imK` with `re²+imI²+imJ²+imK² = 1`, so exactly one is `±1` and the rest
are `0` — bounding each component to `[-1,1]` and case-bashing the resulting `81` combinations. -/
theorem R_75_normSq_one_iff (x : Quaternion ℤ) (h : normSq x = 1) :
    x = 1 ∨ x = -1 ∨ x = R_75_qI ∨ x = -R_75_qI ∨ x = R_75_qJ ∨ x = -R_75_qJ ∨ x = R_75_qK ∨ x = -R_75_qK := by
  rw [normSq_def'] at h
  have hre : -1 ≤ x.re ∧ x.re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have hI : -1 ≤ x.imI ∧ x.imI ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have hJ : -1 ≤ x.imJ ∧ x.imJ ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have hK : -1 ≤ x.imK ∧ x.imK ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  obtain ⟨hre1, hre2⟩ := hre
  obtain ⟨hI1, hI2⟩ := hI
  obtain ⟨hJ1, hJ2⟩ := hJ
  obtain ⟨hK1, hK2⟩ := hK
  have e1 : (1 : Quaternion ℤ).re = 1 := rfl
  have e2 : (1 : Quaternion ℤ).imI = 0 := rfl
  have e3 : (1 : Quaternion ℤ).imJ = 0 := rfl
  have e4 : (1 : Quaternion ℤ).imK = 0 := rfl
  have e5 : (-1 : Quaternion ℤ).re = -1 := rfl
  have e6 : (-1 : Quaternion ℤ).imI = 0 := rfl
  have e7 : (-1 : Quaternion ℤ).imJ = 0 := rfl
  have e8 : (-1 : Quaternion ℤ).imK = 0 := rfl
  have f1 : R_75_qI.re = 0 := rfl
  have f2 : R_75_qI.imI = 1 := rfl
  have f3 : R_75_qI.imJ = 0 := rfl
  have f4 : R_75_qI.imK = 0 := rfl
  have f5 : (-R_75_qI).re = 0 := rfl
  have f6 : (-R_75_qI).imI = -1 := rfl
  have f7 : (-R_75_qI).imJ = 0 := rfl
  have f8 : (-R_75_qI).imK = 0 := rfl
  have g1 : R_75_qJ.re = 0 := rfl
  have g2 : R_75_qJ.imI = 0 := rfl
  have g3 : R_75_qJ.imJ = 1 := rfl
  have g4 : R_75_qJ.imK = 0 := rfl
  have g5 : (-R_75_qJ).re = 0 := rfl
  have g6 : (-R_75_qJ).imI = 0 := rfl
  have g7 : (-R_75_qJ).imJ = -1 := rfl
  have g8 : (-R_75_qJ).imK = 0 := rfl
  have k1 : R_75_qK.re = 0 := rfl
  have k2 : R_75_qK.imI = 0 := rfl
  have k3 : R_75_qK.imJ = 0 := rfl
  have k4 : R_75_qK.imK = 1 := rfl
  have k5 : (-R_75_qK).re = 0 := rfl
  have k6 : (-R_75_qK).imI = 0 := rfl
  have k7 : (-R_75_qK).imJ = 0 := rfl
  have k8 : (-R_75_qK).imK = -1 := rfl
  simp only [Quaternion.ext_iff, e1, e2, e3, e4, e5, e6, e7, e8,
    f1, f2, f3, f4, f5, f6, f7, f8, g1, g2, g3, g4, g5, g6, g7, g8,
    k1, k2, k3, k4, k5, k6, k7, k8]
  interval_cases x.re <;> interval_cases x.imI <;> interval_cases x.imJ <;> interval_cases x.imK <;>
    omega

attribute [dart_ring] R_75

end DartLean
