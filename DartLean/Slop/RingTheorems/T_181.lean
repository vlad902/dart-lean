module

public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.RingProperties.P_41.Def

public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000181`: an NI ring (one whose nilpotent elements form a two-sided ideal) is
Dedekind finite.

Proof: suppose `a * b = 1`. Then `e := 1 - b * a` is idempotent and satisfies `a * e = 0`, so
`x := e * a` squares to zero and is therefore nilpotent. Because the nilpotents are closed under
left multiplication (the NI hypothesis), `y := b * x = b * e * a` is nilpotent too; but `y` is also
idempotent (using `a * b = 1` in the middle), hence `y = 0`. Multiplying back,
`a * y * b = (a * b) * e * (a * b) = e`, so `e = 0`, i.e. `b * a = 1`.

Only the "closed under left multiplication" clause of `P_33` is used. -/
@[dart_ring_theorem]
theorem T_181 : P_33 R → P_41 R := by
  dsimp [P_33, P_41]
  rintro ⟨-, hleft, -⟩
  constructor
  intro a b hab
  -- `e := 1 - b * a` is killed on the left by `a`.
  have hae : a * (1 - b * a) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]
  -- `e` is idempotent.
  have hee : (1 - b * a) * (1 - b * a) = 1 - b * a := by
    have h : (1 - b * a) * (1 - b * a) = 1 - b * a - b * a + b * ((a * b) * a) := by
      noncomm_ring
    rw [h, hab, one_mul]
    noncomm_ring
  -- `x := e * a` squares to zero, hence is nilpotent.
  have hx : IsNilpotent ((1 - b * a) * a) :=
    ⟨2, by rw [pow_two, mul_assoc, ← mul_assoc a, hae, zero_mul, mul_zero]⟩
  -- NI: the nilpotents absorb left multiplication.
  have hy : IsNilpotent (b * ((1 - b * a) * a)) := hleft _ b hx
  -- But `b * e * a` is idempotent.
  have hidem : IsIdempotentElem (b * ((1 - b * a) * a)) := by
    change (b * ((1 - b * a) * a)) * (b * ((1 - b * a) * a)) = b * ((1 - b * a) * a)
    have h1 : (b * ((1 - b * a) * a)) * (b * ((1 - b * a) * a))
        = b * ((1 - b * a) * ((a * b) * ((1 - b * a) * a))) := by noncomm_ring
    rw [h1, hab, one_mul, ← mul_assoc (1 - b * a) (1 - b * a) a, hee]
  have hy0 : b * ((1 - b * a) * a) = 0 := hidem.eq_zero_of_isNilpotent hy
  -- Multiply back to conclude `e = 0`.
  have he0 : (1 : R) - b * a = 0 := by
    have h2 : a * (b * ((1 - b * a) * a)) * b = (a * b) * ((1 - b * a) * (a * b)) := by
      noncomm_ring
    rw [hab, one_mul, mul_one] at h2
    rw [hy0, mul_zero, zero_mul] at h2
    exact h2.symm
  exact (sub_eq_zero.mp he0).symm

end DartLean
