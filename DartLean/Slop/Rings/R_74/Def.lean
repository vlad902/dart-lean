module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Tactic.LinearCombination
public import DartLean.Attributes
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

open Cardinal Quaternion

namespace DartLean

/-- DART's set-builder description of the Hurwitz quaternions: a rational quaternion whose four
coordinates are either all integers, or all lie in `ℤ + 1/2`. -/
def IsHurwitz (x : Quaternion ℚ) : Prop :=
  (∃ a b c d : ℤ, x.re = a ∧ x.imI = b ∧ x.imJ = c ∧ x.imK = d) ∨
  (∃ a b c d : ℤ, x.re = a + 1 / 2 ∧ x.imI = b + 1 / 2 ∧ x.imJ = c + 1 / 2 ∧ x.imK = d + 1 / 2)

theorem isHurwitz_zero : IsHurwitz 0 := Or.inl ⟨0, 0, 0, 0, by simp⟩

theorem isHurwitz_one : IsHurwitz 1 := Or.inl ⟨1, 0, 0, 0, by simp⟩

theorem isHurwitz_neg {x : Quaternion ℚ} (hx : IsHurwitz x) : IsHurwitz (-x) := by
  rcases hx with ⟨a, b, c, d, hr, hi, hj, hk⟩ | ⟨a, b, c, d, hr, hi, hj, hk⟩
  · exact Or.inl ⟨-a, -b, -c, -d, by simp [hr], by simp [hi], by simp [hj], by simp [hk]⟩
  · refine Or.inr ⟨-a - 1, -b - 1, -c - 1, -d - 1, ?_, ?_, ?_, ?_⟩ <;>
      [rw [re_neg, hr]; rw [imI_neg, hi]; rw [imJ_neg, hj]; rw [imK_neg, hk]] <;> push_cast <;> ring

theorem isHurwitz_add {x y : Quaternion ℚ} (hx : IsHurwitz x) (hy : IsHurwitz y) :
    IsHurwitz (x + y) := by
  rcases hx with ⟨a, b, c, d, hxr, hxi, hxj, hxk⟩ | ⟨a, b, c, d, hxr, hxi, hxj, hxk⟩ <;>
    rcases hy with ⟨a', b', c', d', hyr, hyi, hyj, hyk⟩ | ⟨a', b', c', d', hyr, hyi, hyj, hyk⟩
  · exact Or.inl ⟨a + a', b + b', c + c', d + d', by push_cast [re_add, hxr, hyr]; ring,
      by push_cast [imI_add, hxi, hyi]; ring, by push_cast [imJ_add, hxj, hyj]; ring,
      by push_cast [imK_add, hxk, hyk]; ring⟩
  · exact Or.inr ⟨a + a', b + b', c + c', d + d', by push_cast [re_add, hxr, hyr]; ring,
      by push_cast [imI_add, hxi, hyi]; ring, by push_cast [imJ_add, hxj, hyj]; ring,
      by push_cast [imK_add, hxk, hyk]; ring⟩
  · exact Or.inr ⟨a + a', b + b', c + c', d + d', by push_cast [re_add, hxr, hyr]; ring,
      by push_cast [imI_add, hxi, hyi]; ring, by push_cast [imJ_add, hxj, hyj]; ring,
      by push_cast [imK_add, hxk, hyk]; ring⟩
  · exact Or.inl ⟨a + a' + 1, b + b' + 1, c + c' + 1, d + d' + 1,
      by push_cast [re_add, hxr, hyr]; ring, by push_cast [imI_add, hxi, hyi]; ring,
      by push_cast [imJ_add, hxj, hyj]; ring, by push_cast [imK_add, hxk, hyk]; ring⟩

/-- Both factors integer: the product is again integer-coordinate, by the ordinary (untwisted)
Hamilton product formula. -/
theorem isHurwitz_mul_of_int_int {x y : Quaternion ℚ} {a b c d a' b' c' d' : ℤ}
    (hxr : x.re = a) (hxi : x.imI = b) (hxj : x.imJ = c) (hxk : x.imK = d)
    (hyr : y.re = a') (hyi : y.imI = b') (hyj : y.imJ = c') (hyk : y.imK = d') :
    IsHurwitz (x * y) :=
  Or.inl ⟨a * a' - b * b' - c * c' - d * d', a * b' + b * a' + c * d' - d * c',
    a * c' - b * d' + c * a' + d * b', a * d' + b * c' - c * b' + d * a',
    by push_cast [re_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; ring,
    by push_cast [imI_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; ring,
    by push_cast [imJ_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; ring,
    by push_cast [imK_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; ring⟩

/-- One factor integer (`x`), the other (`y`) half-integer: every coordinate of `x * y` picks up
the *same* half-shift `s' ∈ {0, 1/2}` (`s' = 1/2` iff `a+b+c+d` is odd), since all four Hamilton
combinations `a∓b∓c∓d` (with an odd number of minus signs matched to the specific coordinate)
reduce to `a+b+c+d` mod `2`. -/
theorem isHurwitz_mul_of_int_half {x y : Quaternion ℚ} {a b c d a' b' c' d' : ℤ}
    (hxr : x.re = a) (hxi : x.imI = b) (hxj : x.imJ = c) (hxk : x.imK = d)
    (hyr : y.re = a' + 1 / 2) (hyi : y.imI = b' + 1 / 2) (hyj : y.imJ = c' + 1 / 2)
    (hyk : y.imK = d' + 1 / 2) :
    IsHurwitz (x * y) := by
  rcases Int.even_or_odd (a + b + c + d) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk' : (a : ℚ) + b + c + d = k + k := by exact_mod_cast hk
    refine Or.inl ⟨a * a' - b * b' - c * c' - d * d' + k - b - c - d,
      a * b' + b * a' + c * d' - d * c' + k - d, a * c' - b * d' + c * a' + d * b' + k - b,
      a * d' + b * c' - c * b' + d * a' + k - c, ?_, ?_, ?_, ?_⟩
    · rw [re_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imI_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imJ_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imK_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
  · have hk' : (a : ℚ) + b + c + d = 2 * k + 1 := by exact_mod_cast hk
    refine Or.inr ⟨a * a' - b * b' - c * c' - d * d' + k - b - c - d,
      a * b' + b * a' + c * d' - d * c' + k - d, a * c' - b * d' + c * a' + d * b' + k - b,
      a * d' + b * c' - c * b' + d * a' + k - c, ?_, ?_, ?_, ?_⟩
    · rw [re_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imI_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imJ_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imK_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2

/-- `x` half-integer, `y` integer: the mirror image of `isHurwitz_mul_of_int_half`, now driven by
the parity of `a'+b'+c'+d'` (`y`'s integers). -/
theorem isHurwitz_mul_of_half_int {x y : Quaternion ℚ} {a b c d a' b' c' d' : ℤ}
    (hxr : x.re = a + 1 / 2) (hxi : x.imI = b + 1 / 2) (hxj : x.imJ = c + 1 / 2)
    (hxk : x.imK = d + 1 / 2) (hyr : y.re = a') (hyi : y.imI = b') (hyj : y.imJ = c')
    (hyk : y.imK = d') :
    IsHurwitz (x * y) := by
  rcases Int.even_or_odd (a' + b' + c' + d') with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk' : (a' : ℚ) + b' + c' + d' = k + k := by exact_mod_cast hk
    refine Or.inl ⟨a * a' - b * b' - c * c' - d * d' + k - b' - c' - d',
      a * b' + b * a' + c * d' - d * c' + k - c', a * c' - b * d' + c * a' + d * b' + k - d',
      a * d' + b * c' - c * b' + d * a' + k - b', ?_, ?_, ?_, ?_⟩
    · rw [re_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imI_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imJ_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imK_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
  · have hk' : (a' : ℚ) + b' + c' + d' = 2 * k + 1 := by exact_mod_cast hk
    refine Or.inr ⟨a * a' - b * b' - c * c' - d * d' + k - b' - c' - d',
      a * b' + b * a' + c * d' - d * c' + k - c', a * c' - b * d' + c * a' + d * b' + k - d',
      a * d' + b * c' - c * b' + d * a' + k - b', ?_, ?_, ?_, ?_⟩
    · rw [re_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imI_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imJ_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2
    · rw [imK_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hk' / 2

/-- Both factors half-integer: writing `N := a-b-c-d+a'-b'-c'-d'`, every coordinate's "extra"
half-integer contribution reduces to `(N∓1)/2` plus an explicit integer, so the whole product
lands in the integer branch iff `N` is odd, and in the half-integer branch iff `N` is even. -/
theorem isHurwitz_mul_of_half_half {x y : Quaternion ℚ} {a b c d a' b' c' d' : ℤ}
    (hxr : x.re = a + 1 / 2) (hxi : x.imI = b + 1 / 2) (hxj : x.imJ = c + 1 / 2)
    (hxk : x.imK = d + 1 / 2) (hyr : y.re = a' + 1 / 2) (hyi : y.imI = b' + 1 / 2)
    (hyj : y.imJ = c' + 1 / 2) (hyk : y.imK = d' + 1 / 2) :
    IsHurwitz (x * y) := by
  rcases Int.even_or_odd (a - b - c - d + a' - b' - c' - d') with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm' : (a : ℚ) - b - c - d + a' - b' - c' - d' = m + m := by exact_mod_cast hm
    refine Or.inr ⟨a * a' - b * b' - c * c' - d * d' + m - 1,
      a * b' + b * a' + c * d' - d * c' + m + b + c + b' + d',
      a * c' - b * d' + c * a' + d * b' + m + c + d + b' + c',
      a * d' + b * c' - c * b' + d * a' + m + b + d + c' + d', ?_, ?_, ?_, ?_⟩
    · rw [re_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hm' / 2
    · rw [imI_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hm' / 2
    · rw [imJ_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hm' / 2
    · rw [imK_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hm' / 2
  · have hm' : (a : ℚ) - b - c - d + a' - b' - c' - d' = 2 * m + 1 := by exact_mod_cast hm
    refine Or.inl ⟨a * a' - b * b' - c * c' - d * d' + m,
      a * b' + b * a' + c * d' - d * c' + m + 1 + b + c + b' + d',
      a * c' - b * d' + c * a' + d * b' + m + 1 + c + d + b' + c',
      a * d' + b * c' - c * b' + d * a' + m + 1 + b + d + c' + d', ?_, ?_, ?_, ?_⟩
    · rw [re_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hm' / 2
    · rw [imI_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hm' / 2
    · rw [imJ_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hm' / 2
    · rw [imK_mul, hxr, hxi, hxj, hxk, hyr, hyi, hyj, hyk]; push_cast; linear_combination hm' / 2

theorem isHurwitz_mul {x y : Quaternion ℚ} (hx : IsHurwitz x) (hy : IsHurwitz y) :
    IsHurwitz (x * y) := by
  rcases hx with ⟨a, b, c, d, hxr, hxi, hxj, hxk⟩ | ⟨a, b, c, d, hxr, hxi, hxj, hxk⟩ <;>
    rcases hy with ⟨a', b', c', d', hyr, hyi, hyj, hyk⟩ | ⟨a', b', c', d', hyr, hyi, hyj, hyk⟩
  · exact isHurwitz_mul_of_int_int hxr hxi hxj hxk hyr hyi hyj hyk
  · exact isHurwitz_mul_of_int_half hxr hxi hxj hxk hyr hyi hyj hyk
  · exact isHurwitz_mul_of_half_int hxr hxi hxj hxk hyr hyi hyj hyk
  · exact isHurwitz_mul_of_half_half hxr hxi hxj hxk hyr hyi hyj hyk

/-- `RING_000074`, "Hurwitz quaternions": the subring of `ℍ[ℚ]` (the rational quaternions) whose
elements have either all-integer or all-half-integer coordinates. It is the maximal order
containing the Lipschitz quaternions `R_75 = ℍ[ℤ]`. -/
def R_74Subring : Subring (Quaternion ℚ) where
  carrier := {x | IsHurwitz x}
  zero_mem' := isHurwitz_zero
  one_mem' := isHurwitz_one
  add_mem' := isHurwitz_add
  neg_mem' := isHurwitz_neg
  mul_mem' := isHurwitz_mul

@[implicit_reducible]
def R_74 := R_74Subring

/-- `ℍ[ℚ]` is a `DivisionRing` (`ℚ` is a `LinearOrderedField`), so has no zero divisors; a
`Subring` of a domain is again a domain. Both this and the underlying `Ring R_74` instance are
found directly via `R_74`'s reducible unfolding to `↥R_74Subring` and the generic
`SubringClass`-derived instances, rather than being redeclared here via `unfold ...;
infer_instance` (that route synthesizes a second, non-syntactically-equal `Zero`/`Ring` instance
and breaks later `rfl`-closed goals about `(0 : R_74)`). -/
instance : IsDomain R_74 := inferInstance

attribute [dart_ring] R_74

end DartLean
