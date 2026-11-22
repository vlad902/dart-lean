module

public import DartLean.Slop.Socle.LoewyJacobsonPower

/-! # Loewy length when `R ⧸ J` is semisimple

`loewyLengthLeft_eq_succ_of_semisimple_quotient` and `loewyLengthLeft_eq_two_of_semisimple_quotient`
compute the left Loewy length from `J^(n+1) = 0 ≠ J^n`. The right-handed versions for `P_24` rings
are `loewyLengthRight_le_nat_iff_of_P_24`, `loewyLengthRight_eq_succ_of_P_24` and
`loewyLengthRight_eq_two_of_P_24`. For local rings:
`loewyLengthLeft_eq_succ_of_isLocalRing`, `loewyLengthLeft_eq_two_of_isLocalRing` and
`loewyLengthLeft_eq_three_of_isLocalRing`.
-/

@[expose] public section

universe u

namespace DartLean

/-- **Loewy length when `R ⧸ J` is semisimple** (left): if `J^(n+1) = 0 ≠ J^n` then it is `n + 1`. -/
theorem loewyLengthLeft_eq_succ_of_semisimple_quotient {R : Type u} [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {n : ℕ}
    (h1 : Ring.jacobson R ^ (n + 1) = ⊥) (h2 : Ring.jacobson R ^ n ≠ ⊥) :
    loewyLengthLeft R = ((n + 1 : ℕ) : WithTop Ordinal.{u}) :=
  withTop_eq_succ_of_le_of_not_le ((loewyLengthLeft_le_nat_iff _).2 h1)
    (fun h => h2 ((loewyLengthLeft_le_nat_iff _).1 h))

theorem loewyLengthLeft_eq_two_of_semisimple_quotient {R : Type u} [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (h1 : Ring.jacobson R ^ 2 = ⊥) (h2 : Ring.jacobson R ≠ ⊥) : loewyLengthLeft R = 2 := by
  have := loewyLengthLeft_eq_succ_of_semisimple_quotient (R := R) (n := 1) h1
    (by rwa [Submodule.pow_one])
  simpa using this

theorem loewyLengthRight_le_nat_iff_of_P_24 {R : Type u} [Ring R] (hR : P_24 R) (n : ℕ) :
    loewyLengthRight R ≤ n ↔ Ring.jacobson R ^ n = ⊥ := by
  have := isSemisimpleRing_quotient_jacobson_of_P_24
    ((SymmetricRingProperty.symmetric_iff' R P_24).1 hR)
  rw [loewyLengthRight, loewyLengthLeft_le_nat_iff, eq_bot_iff, eq_bot_iff]
  constructor
  · intro h a ha
    have := h (x := MulOpposite.op a)
      ((TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff).2 ha)
    exact MulOpposite.op_injective (by simpa using this)
  · intro h a ha
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
    have := h ((TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff).1 ha)
    simp [Submodule.mem_bot] at this ⊢
    simp [this]

/-- **Right Loewy length for `P_24` rings**: if `J^(n+1) = 0 ≠ J^n` then it is `n + 1`. -/
theorem loewyLengthRight_eq_succ_of_P_24 {R : Type u} [Ring R] (hR : P_24 R) {n : ℕ}
    (h1 : Ring.jacobson R ^ (n + 1) = ⊥) (h2 : Ring.jacobson R ^ n ≠ ⊥) :
    loewyLengthRight R = ((n + 1 : ℕ) : WithTop Ordinal.{u}) :=
  withTop_eq_succ_of_le_of_not_le ((loewyLengthRight_le_nat_iff_of_P_24 hR _).2 h1)
    (fun h => h2 ((loewyLengthRight_le_nat_iff_of_P_24 hR _).1 h))

/-- **Right Loewy length `2`** for `P_24` rings with `J² = 0 ≠ J`. -/
theorem loewyLengthRight_eq_two_of_P_24 {R : Type u} [Ring R] (hR : P_24 R)
    (h1 : Ring.jacobson R ^ 2 = ⊥) (h2 : Ring.jacobson R ≠ ⊥) : loewyLengthRight R = 2 := by
  have hle : loewyLengthRight R ≤ 2 := by
    rw [loewyLengthRight_le_two_iff_of_P_24 hR, ← jacobson_sq_eq_mul]; exact h1
  have hnle : ¬ loewyLengthRight R ≤ 1 := by
    intro h
    have : IsSemisimpleRing Rᵐᵒᵖ := (loewyLengthLeft_le_one_iff (R := Rᵐᵒᵖ)).1 h
    have hR' : IsSemisimpleRing R := (SymmetricRingProperty.symmetric_iff' R P_5).2 this
    exact h2 hR'.jacobson_eq_bot
  have := withTop_eq_succ_of_le_of_not_le (x := loewyLengthRight R) (n := 1) (by simpa using hle)
    (by simpa using hnle)
  simpa using this

/-- **Loewy length of a local ring** (left): if `J^(n+1) = 0 ≠ J^n` then it is `n + 1`. -/
theorem loewyLengthLeft_eq_succ_of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R] {n : ℕ}
    (h1 : Ring.jacobson R ^ (n + 1) = ⊥) (h2 : Ring.jacobson R ^ n ≠ ⊥) :
    loewyLengthLeft R = ((n + 1 : ℕ) : WithTop Ordinal.{u}) := by
  have := isSemisimpleRing_quotient_jacobson_of_P_24 (T_96 (R := R) ‹_›).1
  exact loewyLengthLeft_eq_succ_of_semisimple_quotient h1 h2

/-- Local ring with `J² = 0 ≠ J` has left Loewy length `2`. -/
theorem loewyLengthLeft_eq_two_of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R]
    (h1 : Ring.jacobson R ^ 2 = ⊥) (h2 : Ring.jacobson R ≠ ⊥) : loewyLengthLeft R = 2 := by
  have := loewyLengthLeft_eq_succ_of_isLocalRing (R := R) (n := 1) h1 (by rwa [Submodule.pow_one])
  simpa using this

/-- Local ring with `J³ = 0 ≠ J²` has left Loewy length `3`. -/
theorem loewyLengthLeft_eq_three_of_isLocalRing {R : Type u} [Ring R] [IsLocalRing R]
    (h1 : Ring.jacobson R ^ 3 = ⊥) (h2 : Ring.jacobson R ^ 2 ≠ ⊥) : loewyLengthLeft R = 3 := by
  have := loewyLengthLeft_eq_succ_of_isLocalRing (R := R) (n := 2) h1 h2
  simpa using this

end DartLean
