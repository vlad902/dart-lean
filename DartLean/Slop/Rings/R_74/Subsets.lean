module

public import DartLean.Slop.Rings.R_74.HurwitzNorm
public import DartLean.Slop.Rings.R_74.P_163
public import DartLean.Slop.Rings.R_74.Def
public import DartLean.Ring
public import Mathlib.Tactic.IntervalCases

@[expose] public section

open Quaternion
open Cardinal Quaternion

namespace DartLean

/-! # DART's recorded subset of `RING_000074` (the Hurwitz quaternions)

DART records `SUBSET_000002` (units) `= {±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2}`, the 24-element
binary tetrahedral group `2T`.

The proof is the classical one.  `normSq` is integer-valued on the Hurwitz order
(`R_74_normSq_int`, already in `HurwitzNorm.lean`) and multiplicative, so `x` is a unit iff
`normSq x = 1`: one direction is `R_74_normSq_eq_one`, the other is `x · x̄ = normSq x` together
with the fact that conjugation preserves the order (`isHurwitz_star`).  Solving `normSq x = 1`
then splits along DART's own two-case description of the order:

* all-integer coordinates: `a² + b² + c² + d² = 1` forces one coordinate `±1` and the rest `0`
  — the eight Lipschitz units `±1, ±i, ±j, ±k`;
* all-half-integer coordinates `aᵢ + 1/2`: each `(aᵢ + 1/2)² ≤ 1` already forces `aᵢ ∈ {-1, 0}`,
  i.e. every coordinate is `±1/2` — the sixteen elements `(±1 ± i ± j ± k)/2`.
-/

/-- **A Hurwitz quaternion is a unit exactly when its norm is `1`.** -/
theorem R_74_isUnit_iff_normSq (x : R_74) :
    IsUnit x ↔ normSq (x : Quaternion ℚ) = 1 := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hx.exists_left_inv
    exact R_74_normSq_eq_one hy
  · intro h
    have hstar : IsHurwitz (star (x : Quaternion ℚ)) := isHurwitz_star x.property
    have h1 : (x : Quaternion ℚ) * star (x : Quaternion ℚ) = 1 := by
      rw [Quaternion.self_mul_star, h]; norm_num
    have h2 : star (x : Quaternion ℚ) * (x : Quaternion ℚ) = 1 := by
      rw [Quaternion.star_mul_self, h]; norm_num
    exact ⟨⟨x, ⟨star (x : Quaternion ℚ), hstar⟩, Subtype.ext h1, Subtype.ext h2⟩, rfl⟩

/-- DART's recorded unit set: `{±1, ±i, ±j, ±k}` together with the sixteen quaternions all of
whose coordinates are `±1/2`. -/
def R_74UnitSet : Set R_74 := {x |
  (((x : Quaternion ℚ).re = 1 ∧ (x : Quaternion ℚ).imI = 0 ∧
      (x : Quaternion ℚ).imJ = 0 ∧ (x : Quaternion ℚ).imK = 0) ∨
   ((x : Quaternion ℚ).re = -1 ∧ (x : Quaternion ℚ).imI = 0 ∧
      (x : Quaternion ℚ).imJ = 0 ∧ (x : Quaternion ℚ).imK = 0) ∨
   ((x : Quaternion ℚ).re = 0 ∧ (x : Quaternion ℚ).imI = 1 ∧
      (x : Quaternion ℚ).imJ = 0 ∧ (x : Quaternion ℚ).imK = 0) ∨
   ((x : Quaternion ℚ).re = 0 ∧ (x : Quaternion ℚ).imI = -1 ∧
      (x : Quaternion ℚ).imJ = 0 ∧ (x : Quaternion ℚ).imK = 0) ∨
   ((x : Quaternion ℚ).re = 0 ∧ (x : Quaternion ℚ).imI = 0 ∧
      (x : Quaternion ℚ).imJ = 1 ∧ (x : Quaternion ℚ).imK = 0) ∨
   ((x : Quaternion ℚ).re = 0 ∧ (x : Quaternion ℚ).imI = 0 ∧
      (x : Quaternion ℚ).imJ = -1 ∧ (x : Quaternion ℚ).imK = 0) ∨
   ((x : Quaternion ℚ).re = 0 ∧ (x : Quaternion ℚ).imI = 0 ∧
      (x : Quaternion ℚ).imJ = 0 ∧ (x : Quaternion ℚ).imK = 1) ∨
   ((x : Quaternion ℚ).re = 0 ∧ (x : Quaternion ℚ).imI = 0 ∧
      (x : Quaternion ℚ).imJ = 0 ∧ (x : Quaternion ℚ).imK = -1)) ∨
  (((x : Quaternion ℚ).re = 1/2 ∨ (x : Quaternion ℚ).re = -1/2) ∧
   ((x : Quaternion ℚ).imI = 1/2 ∨ (x : Quaternion ℚ).imI = -1/2) ∧
   ((x : Quaternion ℚ).imJ = 1/2 ∨ (x : Quaternion ℚ).imJ = -1/2) ∧
   ((x : Quaternion ℚ).imK = 1/2 ∨ (x : Quaternion ℚ).imK = -1/2))}

/-- **DART's `SUBSET_000002` for `RING_000074`**: the units of the Hurwitz order are the
`24` elements `±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2`. -/
@[dart_ring_fact]
theorem R_74_units_eq : units R_74 = R_74UnitSet := by
  ext x
  rw [Set.mem_ofPred_eq, R_74_isUnit_iff_normSq]
  simp only [R_74UnitSet, Set.mem_ofPred_eq]
  constructor
  · intro h
    rw [normSq_def'] at h
    rcases x.property with ⟨a, b, c, d, hr, hi, hj, hk⟩ | ⟨a, b, c, d, hr, hi, hj, hk⟩
    · -- all-integer coordinates: `a² + b² + c² + d² = 1`
      rw [hr, hi, hj, hk] at h
      have hZ : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by exact_mod_cast h
      refine Or.inl ?_
      have ha : -1 ≤ a ∧ a ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
      have hb : -1 ≤ b ∧ b ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
      have hc : -1 ≤ c ∧ c ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
      have hd : -1 ≤ d ∧ d ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
      obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
      obtain ⟨hc1, hc2⟩ := hc; obtain ⟨hd1, hd2⟩ := hd
      have hcoord : (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
          (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = -1 ∧ c = 0 ∧ d = 0) ∨
          (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = -1 ∧ d = 0) ∨
          (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = -1) := by
        interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
          omega
      rw [hr, hi, hj, hk]
      rcases hcoord with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
        ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
        ⟨e1, e2, e3, e4⟩ <;> subst e1 <;> subst e2 <;> subst e3 <;> subst e4 <;> norm_num
    · -- all-half-integer coordinates: each `(aᵢ + 1/2)² ≤ 1`
      rw [hr, hi, hj, hk] at h
      refine Or.inr ⟨?_, ?_, ?_, ?_⟩
      · have hbnd : ((a : ℚ) + 1/2) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg ((b : ℚ) + 1/2), sq_nonneg ((c : ℚ) + 1/2),
            sq_nonneg ((d : ℚ) + 1/2)]
        have hlo : (-2 : ℚ) < (a : ℚ) := by nlinarith
        have hhi : ((a : ℚ)) < 1 := by nlinarith
        have hlo' : (-2 : ℤ) < a := by exact_mod_cast hlo
        have hhi' : (a : ℤ) < 1 := by exact_mod_cast hhi
        rw [hr]
        interval_cases a <;> norm_num
      · have hbnd : ((b : ℚ) + 1/2) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg ((a : ℚ) + 1/2), sq_nonneg ((c : ℚ) + 1/2),
            sq_nonneg ((d : ℚ) + 1/2)]
        have hlo : (-2 : ℚ) < (b : ℚ) := by nlinarith
        have hhi : ((b : ℚ)) < 1 := by nlinarith
        have hlo' : (-2 : ℤ) < b := by exact_mod_cast hlo
        have hhi' : (b : ℤ) < 1 := by exact_mod_cast hhi
        rw [hi]
        interval_cases b <;> norm_num
      · have hbnd : ((c : ℚ) + 1/2) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg ((a : ℚ) + 1/2), sq_nonneg ((b : ℚ) + 1/2),
            sq_nonneg ((d : ℚ) + 1/2)]
        have hlo : (-2 : ℚ) < (c : ℚ) := by nlinarith
        have hhi : ((c : ℚ)) < 1 := by nlinarith
        have hlo' : (-2 : ℤ) < c := by exact_mod_cast hlo
        have hhi' : (c : ℤ) < 1 := by exact_mod_cast hhi
        rw [hj]
        interval_cases c <;> norm_num
      · have hbnd : ((d : ℚ) + 1/2) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg ((a : ℚ) + 1/2), sq_nonneg ((b : ℚ) + 1/2),
            sq_nonneg ((c : ℚ) + 1/2)]
        have hlo : (-2 : ℚ) < (d : ℚ) := by nlinarith
        have hhi : ((d : ℚ)) < 1 := by nlinarith
        have hlo' : (-2 : ℤ) < d := by exact_mod_cast hlo
        have hhi' : (d : ℤ) < 1 := by exact_mod_cast hhi
        rw [hk]
        interval_cases d <;> norm_num
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · rw [normSq_def']
      rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        rw [h1, h2, h3, h4] <;> norm_num
    · rw [normSq_def']
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
        rcases h4 with h4 | h4 <;> rw [h1, h2, h3, h4] <;> norm_num

@[dart_ring_fact]
theorem R_74_nilpotents_eq : nilpotents R_74 = {0} := by
  dsimp [nilpotents]
  ext x
  rw [Set.mem_ofPred_eq, isNilpotent_iff_eq_zero, Set.mem_singleton_iff]

@[dart_ring_fact]
theorem R_74_zeroDivisors_eq : zeroDivisors R_74 = {0} := by
  dsimp [zeroDivisors]
  ext x
  rw [Set.mem_ofPred_eq, mem_nonZeroDivisors_iff_ne_zero, ne_eq, not_not, Set.mem_singleton_iff]

@[dart_ring_fact]
theorem R_74_idempotents_eq : idempotents R_74 = {0, 1} := by
  dsimp [idempotents]
  ext x
  rw [Set.mem_ofPred_eq, IsIdempotentElem.iff_eq_zero_or_one, Set.mem_insert_iff,
    Set.mem_singleton_iff]

end DartLean
