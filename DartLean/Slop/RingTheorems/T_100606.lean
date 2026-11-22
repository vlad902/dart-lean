module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingProperties.P_178.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100606` — duo (L) ∧ subdirectly irreducible ⟹ uniform (L)

**Proof.**  Let `H ≠ 0` be the heart (the two-sided ideal contained in every nonzero two-sided
ideal).  In a left duo ring every left ideal is two-sided, so every nonzero left ideal contains
`H`, and two nonzero left ideals meet in `H ≠ 0`.

The other side fails: `duo (L) ∧ SI ⟹ uniform (R)` is refuted by `RING_38` (`k[x;σ]/(x²)`).

**Citation.**  None; this project's own proof. -/

variable {R : Type u} [Ring R]

/-- **T_100606** (`0:178 ∧ 2:84 ⟹ 2:105`): *a subdirectly irreducible left duo ring is left
uniform.* -/
@[dart_ring_theorem]
theorem T_100606 : P_178 R ∧ P_84.left R → P_105.left R := by
  rintro ⟨⟨H, hH, hmin⟩, hduo⟩
  obtain ⟨h, hhH, hh0⟩ : ∃ h ∈ H, h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hH (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot R).mpr (hc x hx))
  refine ⟨⟨h, 0, hh0⟩, fun I J hI hJ => ?_⟩
  have := hduo I
  have := hduo J
  have hmem : ∀ K : Ideal R, K.IsTwoSided → K ≠ ⊥ → h ∈ K := by
    intro K _ hK
    have hK' : K.toTwoSided ≠ ⊥ := by
      intro hc
      apply hK
      rw [← Ideal.asIdeal_toTwoSided K, hc]
      rfl
    exact Ideal.mem_toTwoSided.mp (hmin _ hK' hhH)
  intro hc
  have : h ∈ I ⊓ J := ⟨hmem I (hduo I) hI, hmem J (hduo J) hJ⟩
  rw [hc] at this
  exact hh0 this

/-- **T_100606, mirror** (`0:178 ∧ 3:84 ⟹ 3:105`). -/
theorem T_100606_right : P_178 R ∧ P_84.right R → P_105.right R := by
  rintro ⟨h178, h84⟩
  exact T_100606 (R := Rᵐᵒᵖ) ⟨P_178.symmetric h178, h84⟩

end DartLean
