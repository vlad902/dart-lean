module

public import DartLean.Slop.Rings.R_79.Def
public import DartLean.Slop.Rings.R_79.Properties
public import DartLean.Ring

@[expose] public section

namespace DartLean

open R_15.Split

@[dart_ring_fact]
theorem R_79_nilpotents_eq : nilpotents R_79 = {0} := by
  have := R_79_isDomain; ext x; simp [nilpotents]

@[dart_ring_fact]
theorem R_79_idempotents_eq : idempotents R_79 = {0, 1} := by
  have := R_79_isDomain; ext x; simp [idempotents]

@[dart_ring_fact]
theorem R_79_zeroDivisors_eq : zeroDivisors R_79 = {0} := by
  have := R_79_isDomain; ext x; simp [zeroDivisors]

/-- **`SUB_2` for `RING_000079`**: the units are `±1`.  Cohn's degree is additive on nonzero
elements, so a unit and its inverse have degree `0`, i.e. are integers `κ, μ` with `κμ = 1` in
`R_79`, hence in `ℤ` (`ℤ → R_79` is injective). -/
theorem R_79_mem_units_iff (x : R_79) : x ∈ units R_79 ↔ x = 1 ∨ x = -1 := by
  have := R_79_isDomain
  change IsUnit x ↔ _
  constructor
  · rintro ⟨u, rfl⟩
    have hy : (u : R_79) * ↑u⁻¹ = 1 := u.mul_inv
    have hx0 : (u : R_79) ≠ 0 := fun h => by rw [h, zero_mul] at hy; exact zero_ne_one hy
    have hy0 : (↑u⁻¹ : R_79) ≠ 0 := fun h => by rw [h, mul_zero] at hy; exact zero_ne_one hy
    have h1 := R_79.degN_mul hx0 hy0
    have h0 : cohnPres_79.degN (1 : R_79) = 0 := by
      have := R_79.degN_mul (one_ne_zero (α := R_79)) (one_ne_zero (α := R_79))
      rw [one_mul] at this; omega
    rw [hy, h0] at h1
    obtain ⟨κ, hκ⟩ := R_79.eq_intCast_of_degN_eq_zero hx0 (by omega)
    obtain ⟨μ, hμ⟩ := R_79.eq_intCast_of_degN_eq_zero hy0 (by omega)
    rw [hκ, hμ, ← Int.cast_mul] at hy
    have hκμ : κ * μ = 1 := by
      have := R_79.ev_intCast_nil (κ * μ)
      rw [hy] at this
      have h1' := R_79.ev_intCast_nil 1
      rw [Int.cast_one] at h1'
      rw [h1'] at this
      exact this.symm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hκμ with h | h
    · left; rw [hκ, h, Int.cast_one]
    · right; rw [hκ, h, Int.cast_neg, Int.cast_one]
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

/-- `units R_79` as a set (`R_79_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_79_units_eq :
    (units R_79 : Set R_79) = {x : R_79 | x = 1 ∨ x = -1} :=
  Set.ext fun y => R_79_mem_units_iff (x := y)

end DartLean
