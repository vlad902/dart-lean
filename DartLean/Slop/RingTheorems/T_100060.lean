module

public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Socle.ModuleSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100060` — a prime ring with nonzero socle has essential socle

Proof: the left socle `S` is a two-sided ideal (`socle_isTwoSided`).  Given a nonzero left ideal
`K`, pick `0 ≠ s ∈ S`, `0 ≠ k ∈ K`.  Primeness gives `r` with `s r k ≠ 0`, and
`s r k ∈ S ∩ K` (`S` is closed under right multiplication, `K` under left multiplication).
Compare Lam, *A First Course in Noncommutative Rings*, §12, example (6) after (12.2), p. 193:
in a prime ring with nonzero socle, every minimal left ideal lies in every nonzero ideal.
-/

variable {R : Type u} [Ring R]

/-- **Side `2`**: a prime ring with nonzero left socle has essential left socle. -/
@[dart_ring_theorem]
theorem T_100060 : P_9 R ∧ P_100.left R → P_101.left R := by
  rintro ⟨hprime, hsoc⟩ K hK
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsoc
  obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hex : ∃ r : R, s * r * k ≠ 0 := by
    by_contra h
    push Not at h
    rcases hprime s k h with h' | h'
    · exact hs0 h'
    · exact hk0 h'
  obtain ⟨r, hr⟩ := hex
  have h1 : s * r * k ∈ Ring.socle R := Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hs)
  have h2 : s * r * k ∈ K := K.smul_mem (s * r) hk
  intro hbot
  have : s * r * k ∈ Ring.socle R ⊓ K := ⟨h1, h2⟩
  rw [hbot] at this
  exact hr ((Submodule.mem_bot R).mp this)

/-- **Side `3`** mirror: a prime ring with nonzero right socle has essential right socle. -/
theorem T_100060_right : P_9 R ∧ P_100.right R → P_101.right R := by
  rintro ⟨hprime, hsoc⟩
  exact T_100060 (R := Rᵐᵒᵖ) ⟨P_9.symmetric hprime, hsoc⟩

end DartLean
