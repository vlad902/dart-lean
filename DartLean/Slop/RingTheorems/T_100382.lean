module

public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.Regular.AbelianExchange
public import DartLean.Slop.Regular.StableRange

@[expose] public section

universe u

namespace DartLean

/-! # `T_100382` — quasi-duo and top regular ⟹ stable range 1

**Citation** (`T_100382/CITE.yaml`): H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. 37 (1995),
no. 1, 21–31 (DaRT `PUB_000019`), for "`R` quasi-duo ⟹ `R ⧸ J(R)` reduced"; the rest of the
argument is assembled here.

**Strengthening.**  The entry has quasi-duo on the right (`symmetric: false`, so DaRT adds the
mirror); the theorem takes quasi-duo on the left *or* on the right, which is the entry together
with its mirror.

Proof (left case): `sq_eq_zero_of_quasiDuo` makes `R ⧸ J(R)` reduced, hence abelian
(`isAbelianRing_of_sq_eq_zero`); an abelian von Neumann regular ring is an exchange ring
(`isExchange_of_vonNeumannRegular_of_isAbelianRing`, below: if `a = a y a` then `e = a y` is a
central idempotent with `a e = a`, and `b (1 - e) = 1 - e` when `a + b = 1`); an abelian exchange
ring has stable range 1 (`AbelianExchange.isStableRange1_of_isExchange_of_isAbelianRing`); and
stable range 1 lifts modulo `J(R)` (`isStableRange1_of_quotient_jacobson`).  This avoids the
"strongly regular ⟹ unit-regular" step of the informal sketch. -/

/-- **An abelian von Neumann regular ring is an exchange ring.**  Given `a + b = 1` and
`a = a y a`, the idempotent `e = a y` is central, so `a e = e a = a` and
`b (1 - e) = (1 - a)(1 - e) = 1 - e`; take `r = y`, `s = 1 - e`. -/
theorem isExchange_of_vonNeumannRegular_of_isAbelianRing {S : Type u} [Ring S]
    (hreg : ∀ x : S, ∃ y : S, x = x * y * x) (hab : IsAbelianRing S) : IsExchange S := by
  intro a b hsum
  obtain ⟨y, hy⟩ := hreg a
  have he : IsIdempotentElem (a * y) := by
    change a * y * (a * y) = a * y
    rw [← mul_assoc, ← hy]
  have hae : a * (a * y) = a := by
    rw [← hab _ he a, ← hy]
  have hb : b = 1 - a := by rw [← hsum]; abel
  have hbe : b * (1 - a * y) = 1 - a * y := by
    rw [hb, sub_mul, one_mul, mul_sub, mul_one, hae]; abel
  refine ⟨y, 1 - a * y, he, ?_, ?_⟩
  · rw [hbe]; exact he.one_sub
  · rw [hbe]; abel

variable {R : Type u} [Ring R]

/-- The left half of **T_100382**: a left quasi-duo, top regular ring has stable range 1. -/
theorem T_100382_of_left (hqd : P_96.left R) (htr : P_31 R) : P_27 R := by
  have habQ : IsAbelianRing (R ⧸ Ring.jacobson R) :=
    isAbelianRing_of_sq_eq_zero (sq_eq_zero_of_quasiDuo hqd)
  exact isStableRange1_of_quotient_jacobson
    (AbelianExchange.isStableRange1_of_isExchange_of_isAbelianRing
      (isExchange_of_vonNeumannRegular_of_isAbelianRing htr habQ) habQ)

/-- **T_100382** (with its mirror): a quasi-duo (`PROP_000096`, on the left or on the right), top
regular (`PROP_000031`) ring has stable range 1 (`PROP_000027`). -/
@[dart_ring_theorem]
theorem T_100382 : (P_96.left R ∨ P_96.right R) ∧ P_31 R → P_27 R := by
  rintro ⟨hqd | hqd, htr⟩
  · exact T_100382_of_left hqd htr
  · exact (SymmetricRingProperty.symmetric_iff R P_27).mpr
      (T_100382_of_left (R := Rᵐᵒᵖ) hqd (P_31.symmetric htr))

end DartLean
