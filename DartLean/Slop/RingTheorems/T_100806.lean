module

public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_105.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100806` — semiprime ∧ left uniform ⟹ prime

**Proof.**  Elementary; no published statement of exactly this rule is known, so it is
uncited.  Let `a R b = 0` with `a, b ≠ 0`.  The left ideals
`J = {y | a R y = 0}` (containing `b`) and `I = {x | x R J = 0}` (containing `a`) are nonzero,
and every `x ∈ I ∩ J` has `x R x ⊆ I R J = 0`, so `x = 0` by semiprimeness.  Two nonzero left
ideals with zero intersection contradict left uniformity.

The proof only uses that two nonzero left ideals meet; in particular it shows
*semiprime ∧ (any two nonzero two-sided ideals meet) ⟹ prime*, but that hypothesis is not a DaRT
property.  Semiprimeness cannot be dropped: `ℤ/4` is uniform and not prime.
-/

namespace SemiprimeUniform

variable {R : Type u} [Ring R]

/-- `{y | a R y = 0}` as a left ideal. -/
def annR (a : R) : Ideal R where
  carrier := {y | ∀ r, a * r * y = 0}
  add_mem' {x y} hx hy r := by rw [mul_add, hx r, hy r, add_zero]
  zero_mem' r := by simp
  smul_mem' s y hy r := by simpa [mul_assoc] using hy (r * s)

/-- `{x | x R J = 0}` as a left ideal. -/
def annL (J : Ideal R) : Ideal R where
  carrier := {x | ∀ r, ∀ y ∈ J, x * r * y = 0}
  add_mem' {x z} hx hz r y hy := by rw [add_mul, add_mul, hx r y hy, hz r y hy, add_zero]
  zero_mem' r y _ := by simp
  smul_mem' s x hx r y hy := by
    have h := hx r y hy
    simp only [smul_eq_mul, mul_assoc] at h ⊢
    rw [h, mul_zero]

/-- **Semiprime ∧ any two nonzero left ideals meet ⟹ prime.** -/
theorem prime_of_semiprime_of_uniform (h11 : P_11.toPred R)
    (h105 : ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥) : P_9.toPred R := by
  intro a b hab
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  refine h105 (annL (annR a)) (annR a) ?_ ?_ ?_
  · intro h
    have : a ∈ annL (annR a) := fun r y hy => (show ∀ r, a * r * y = 0 from hy) r
    rw [h, Submodule.mem_bot] at this
    exact ha this
  · intro h
    have : b ∈ annR a := hab
    rw [h, Submodule.mem_bot] at this
    exact hb this
  · rw [eq_bot_iff]
    rintro x ⟨hxI, hxJ⟩
    exact (Submodule.mem_bot R).mpr (h11 x fun r => hxI r x hxJ)

end SemiprimeUniform

variable {R : Type u} [Ring R]

/-- **T_100806** (matching `T_100806/LOG.yaml`, side codes `0:11 ∧ 2:105 ⟹ 0:9`):
*semiprime ∧ left uniform ⟹ prime.* -/
@[dart_ring_theorem]
theorem T_100806 : P_11 R ∧ P_105.left R → P_9 R := fun ⟨h11, h105⟩ =>
  SemiprimeUniform.prime_of_semiprime_of_uniform h11 h105.2

/-- **T_100806, mirror** (side codes `0:11 ∧ 3:105 ⟹ 0:9`): *semiprime ∧ right uniform ⟹ prime.* -/
theorem T_100806_right : P_11 R ∧ P_105.right R → P_9 R := fun ⟨h11, h105⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_9).mpr
    (SemiprimeUniform.prime_of_semiprime_of_uniform (P_11.symmetric h11) h105.2)

end DartLean
