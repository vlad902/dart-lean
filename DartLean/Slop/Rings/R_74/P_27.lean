module

public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Rings.R_74.Def
public import DartLean.Slop.Rings.R_74.HurwitzNorm

@[expose] public section

open Quaternion

namespace DartLean

/-! # `RING_000074` (the Hurwitz quaternions) does not have stable range 1

DART's witness, verbatim: "set `x = 1013 i`, `a = 2 i`, `b = 2025`; then for nonzero `y` the
element `a + y b` can't have norm 1".  `PROP_000027` normalizes as `x * a + b = 1`, which forces
`b = 1 - (1013 i)(2 i) = 2027` (DART's `2025` is off by two).

The norm form of a Hurwitz quaternion is a nonnegative **integer** (`DartLean.R_74_normSq_int`), so a
unit has norm `1` (`R_74_isUnit_normSq`).  Writing `2 y = (c₀, c₁, c₂, c₃)` with `cᵢ : ℤ` — legal
for every Hurwitz `y`, integral or half-integral — the norm of `2i + 2027 y` scaled by `4` is
`(2027 c₀)² + (4 + 2027 c₁)² + (2027 c₂)² + (2027 c₃)²`, which is `2027 · K + 16`; setting the norm
to `1` would make `2027` divide `12`. -/

/-- Doubling a Hurwitz quaternion lands in `ℤ⁴`. -/
theorem R_74_two_smul_isInt {q : Quaternion ℚ} (h : IsHurwitz q) :
    ∃ c₀ c₁ c₂ c₃ : ℤ, 2 * q.re = (c₀ : ℚ) ∧ 2 * q.imI = (c₁ : ℚ) ∧ 2 * q.imJ = (c₂ : ℚ) ∧
      2 * q.imK = (c₃ : ℚ) := by
  rcases h with ⟨a, b, c, d, hr, hi, hj, hk⟩ | ⟨a, b, c, d, hr, hi, hj, hk⟩
  · exact ⟨2 * a, 2 * b, 2 * c, 2 * d, by rw [hr]; push_cast; ring, by rw [hi]; push_cast; ring,
      by rw [hj]; push_cast; ring, by rw [hk]; push_cast; ring⟩
  · exact ⟨2 * a + 1, 2 * b + 1, 2 * c + 1, 2 * d + 1, by rw [hr]; push_cast; ring,
      by rw [hi]; push_cast; ring, by rw [hj]; push_cast; ring, by rw [hk]; push_cast; ring⟩

/-- A unit of the Hurwitz quaternions has norm `1`. -/
theorem R_74_isUnit_normSq {f : R_74} (h : IsUnit f) : normSq (f : Quaternion ℚ) = 1 := by
  obtain ⟨g, hg⟩ := h.exists_right_inv
  have hg' : (f : Quaternion ℚ) * (g : Quaternion ℚ) = 1 := congrArg Subtype.val hg
  have hmul : normSq (f : Quaternion ℚ) * normSq (g : Quaternion ℚ) = 1 := by
    rw [← map_mul, hg']; simp
  obtain ⟨n, hn⟩ := DartLean.R_74_normSq_int (x := (f : Quaternion ℚ)) f.property
  obtain ⟨m, hm⟩ := DartLean.R_74_normSq_int (x := (g : Quaternion ℚ)) g.property
  rw [hn, hm] at hmul
  have hnm : n * m = 1 := by exact_mod_cast hmul
  have hn0 : (0 : ℤ) ≤ n := by
    have := normSq_nonneg (a := (f : Quaternion ℚ))
    rw [hn] at this
    exact_mod_cast this
  rw [hn, Int.eq_one_of_dvd_one hn0 ⟨m, hnm.symm⟩]
  norm_num

/-- `i`, as a rational quaternion. -/
def qI74 : Quaternion ℚ := ⟨0, 1, 0, 0⟩

/-- `a = 2i`. -/
def a74 : Quaternion ℚ := ((2 : ℤ) : Quaternion ℚ) * qI74
/-- `b = 2027 = 1 - (1013 i)(2 i)`. -/
def b74 : Quaternion ℚ := ((2027 : ℤ) : Quaternion ℚ)
/-- `x = 1013 i`. -/
def x74 : Quaternion ℚ := ((1013 : ℤ) : Quaternion ℚ) * qI74

theorem qI74_re : qI74.re = 0 := rfl
theorem qI74_imI : qI74.imI = 1 := rfl
theorem qI74_imJ : qI74.imJ = 0 := rfl
theorem qI74_imK : qI74.imK = 0 := rfl

theorem a74_re : a74.re = 0 := by
  simp only [a74, Quaternion.re_mul, Quaternion.re_intCast, Quaternion.imI_intCast,
    Quaternion.imJ_intCast, Quaternion.imK_intCast, qI74_re, qI74_imI, qI74_imJ, qI74_imK]
  ring
theorem a74_imI : a74.imI = 2 := by
  simp only [a74, Quaternion.imI_mul, Quaternion.re_intCast, Quaternion.imI_intCast,
    Quaternion.imJ_intCast, Quaternion.imK_intCast, qI74_re, qI74_imI, qI74_imJ, qI74_imK]
  norm_num
theorem a74_imJ : a74.imJ = 0 := by
  simp only [a74, Quaternion.imJ_mul, Quaternion.re_intCast, Quaternion.imI_intCast,
    Quaternion.imJ_intCast, Quaternion.imK_intCast, qI74_re, qI74_imI, qI74_imJ, qI74_imK]
  ring
theorem a74_imK : a74.imK = 0 := by
  simp only [a74, Quaternion.imK_mul, Quaternion.re_intCast, Quaternion.imI_intCast,
    Quaternion.imJ_intCast, Quaternion.imK_intCast, qI74_re, qI74_imI, qI74_imJ, qI74_imK]
  ring
theorem b74_re : b74.re = 2027 := by simp only [b74, Quaternion.re_intCast]; norm_num
theorem b74_imI : b74.imI = 0 := by simp only [b74, Quaternion.imI_intCast]
theorem b74_imJ : b74.imJ = 0 := by simp only [b74, Quaternion.imJ_intCast]
theorem b74_imK : b74.imK = 0 := by simp only [b74, Quaternion.imK_intCast]

theorem a74_isHurwitz : IsHurwitz a74 :=
  Or.inl ⟨0, 2, 0, 0, by rw [a74_re]; norm_num, by rw [a74_imI]; norm_num,
    by rw [a74_imJ]; norm_num, by rw [a74_imK]; norm_num⟩

theorem b74_isHurwitz : IsHurwitz b74 :=
  Or.inl ⟨2027, 0, 0, 0, by rw [b74_re]; norm_num, by rw [b74_imI]; norm_num,
    by rw [b74_imJ]; norm_num, by rw [b74_imK]; norm_num⟩

theorem x74_isHurwitz : IsHurwitz x74 := by
  refine Or.inl ⟨0, 1013, 0, 0, ?_, ?_, ?_, ?_⟩ <;>
    simp only [x74, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_intCast, Quaternion.imI_intCast, Quaternion.imJ_intCast,
      Quaternion.imK_intCast, qI74_re, qI74_imI, qI74_imJ, qI74_imK] <;> norm_num

/-- `a = 2i`, as an element of `R_74`. -/
def a74R : R_74 := ⟨a74, a74_isHurwitz⟩
/-- `b = 2027`, as an element of `R_74`. -/
def b74R : R_74 := ⟨b74, b74_isHurwitz⟩
/-- `x = 1013 i`, as an element of `R_74`. -/
def x74R : R_74 := ⟨x74, x74_isHurwitz⟩

theorem R_74_witness_eq : x74R * a74R + b74R = 1 := by
  refine Subtype.ext ?_
  change x74 * a74 + b74 = 1
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp only [x74, a74, b74, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_intCast, Quaternion.imI_intCast, Quaternion.imJ_intCast,
      Quaternion.imK_intCast, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
      Quaternion.imK_one, qI74_re, qI74_imI, qI74_imJ, qI74_imK] <;> norm_num

/-- `PROP_000027` (stable range 1) fails for `RING_000074`. -/
@[dart_ring_property]
theorem not_P_27_R_74 : ¬ P_27 R_74 := by
  refine StableRangeRefute.not_isStableRange1_of_witness (R := R_74) a74R b74R x74R
    R_74_witness_eq ?_
  intro y hy
  have hn := R_74_isUnit_normSq hy
  set q : Quaternion ℚ := ((a74R + y * b74R : R_74) : Quaternion ℚ) with hq
  have hqv : q = a74 + (y : Quaternion ℚ) * b74 := rfl
  obtain ⟨c₀, c₁, c₂, c₃, h0, h1, h2, h3⟩ := R_74_two_smul_isInt (q := (y : Quaternion ℚ)) y.property
  rw [normSq_def', hqv] at hn
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    a74_re, a74_imI, a74_imJ, a74_imK, b74_re, b74_imI, b74_imJ, b74_imK] at hn
  have hE : ((2027 * c₀) ^ 2 + (4 + 2027 * c₁) ^ 2 + (2027 * c₂) ^ 2 + (2027 * c₃) ^ 2 : ℚ)
      = 4 := by
    rw [← h0, ← h1, ← h2, ← h3]
    linear_combination 4 * hn
  have hEZ : (2027 * c₀) ^ 2 + (4 + 2027 * c₁) ^ 2 + (2027 * c₂) ^ 2 + (2027 * c₃) ^ 2
      = (4 : ℤ) := by exact_mod_cast hE
  have h12 : (12 : ℤ) = 2027 * (-(2027 * c₀ ^ 2 + 8 * c₁ + 2027 * c₁ ^ 2 + 2027 * c₂ ^ 2
      + 2027 * c₃ ^ 2)) := by linear_combination hEZ
  have hdvd : (2027 : ℤ) ∣ 12 := ⟨_, h12⟩
  norm_num at hdvd

end DartLean
