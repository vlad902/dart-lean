module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_31.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000035`: von Neumann regular ⟺ semiprimitive AND top regular.

`P_14 R` is `∀ x : R, ∃ y, x = x * y * x`; `P_6 R` is `Ring.jacobson R = ⊥`; `P_31 R`
("top regular") is `∀ x : R ⧸ Ring.jacobson R, ∃ y, x = x * y * x`, i.e. von Neumann
regularity of the quotient by the Jacobson radical rather than of `R` itself.

Forward direction: the only real content is `von Neumann regular ⟹ J(R) = 0`. If
`x ∈ J(R)` and `x = x * y * x`, then `x * (1 - y * x) = 0`, and `1 - y * x` is a unit
because `-(y * x) ∈ J(R)` (`TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left`);
hence `x = 0`. Given `J(R) = ⊥`, top regularity is then just regularity of `R` transported
along `R ⧸ J(R) ≃+* R ⧸ ⊥ ≃+* R`.

Backward direction: `P_6` collapses the quotient, so `P_31` transports back along the same
isomorphism. Note that `P_31` alone is strictly weaker than `P_14` (every local ring is top
regular, since `R ⧸ J(R)` is a division ring, but `ℤ⧸4` is not von Neumann regular), so the
`P_6` conjunct is genuinely needed — the rule is not a disguised triviality in that direction.

`PROP_000014`, `PROP_000006` and `PROP_000031` are this repo's `P_14`/`P_6`/`P_31`; the proof
only needs `RingEquiv.quotientBot` and `Ideal.quotEquivOfEq`.

All three properties are `SymmetricRingProperty`, matching `side = 0` on every `ring_deduced`
call in DART's rule. -/
@[dart_ring_theorem]
theorem T_35 : P_14 R ↔ P_6 R ∧ P_31 R := by
  dsimp [P_14, P_6, P_31]
  constructor
  · intro h
    -- von Neumann regular ⟹ `J(R) = ⊥`.
    have hJ : Ring.jacobson R = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨y, hy⟩ := h x
      have hunit : IsUnit (1 + -(y * x)) := by
        simpa using
          TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
            (neg_mem (Ideal.mul_mem_left _ y hx)) 1
      have hzero : x * (1 + -(y * x)) = 0 := by
        rw [mul_add, mul_one, mul_neg, ← mul_assoc, ← hy, add_neg_cancel]
      exact hunit.mul_left_eq_zero.mp hzero
    refine ⟨hJ, ?_⟩
    -- With `J(R) = ⊥`, the quotient is isomorphic to `R` itself.
    exact vnr_of_ringEquiv ((Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot R)).symm h
  · rintro ⟨hJ, htop⟩
    exact vnr_of_ringEquiv ((Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot R)) htop

end DartLean
