module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_36.Def
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

namespace DartLean

namespace T_44Aux

variable {R : Type*} [Ring R] [IsReduced R]

end T_44Aux

variable {R : Type*} [Ring R]

/-- DART `LOG_000044`: a reduced ring is symmetric (`a * b * c = 0 → a * c * b = 0`).

This is the classical result that reduced rings are symmetric (Anderson–Camillo). The proof only
uses that in a reduced ring `x * y = 0 ↔ y * x = 0` and that such an annihilation survives the
insertion of an arbitrary element (`DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero`):

* from `(a * b) * c = 0` we get `c * (a * b) = 0`, i.e. `(c * a) * b = 0`;
* inserting `c` gives `(c * a) * c * b = 0`, i.e. `c * (a * c * b) = 0`;
* flipping again, `(a * c * b) * c = 0`, and inserting `a` gives `(a * c * b) * a * c = 0`;
* multiplying on the right by `b` yields `(a * c * b) ^ 2 = 0`, so `a * c * b = 0` by reducedness.
-/
@[dart_ring_theorem]
theorem T_44 : P_10 R → P_36 R := by
  dsimp [P_10, P_36]
  intro hred a b c habc
  have : IsReduced R := hred
  -- `c * (a * b) = 0`
  have h1 : c * a * b = 0 := by
    have := DartLean.IsReduced.mul_eq_zero_comm ‹_› habc
    rwa [← mul_assoc] at this
  -- insert `c`: `c * a * c * b = 0`, i.e. `c * (a * c * b) = 0`
  have h2 : c * (a * c * b) = 0 := by
    have := DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero h1 c
    simpa [mul_assoc] using this
  -- flip: `(a * c * b) * c = 0`
  have h3 : a * c * b * c = 0 := DartLean.IsReduced.mul_eq_zero_comm ‹_› h2
  -- insert `a`: `(a * c * b) * a * c = 0`
  have h4 : a * c * b * a * c = 0 := DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero h3 a
  have h5 : a * c * b * (a * c * b) = 0 := by
    have : a * c * b * (a * c * b) = a * c * b * a * c * b := by simp [mul_assoc]
    rw [this, h4, zero_mul]
  exact IsReduced.eq_zero _ ⟨2, by rw [pow_two]; exact h5⟩

end DartLean
