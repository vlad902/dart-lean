module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_16.Meta
public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.Modules.FreeIdempotentIdeal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100803` — fully semiprime ∧ free ideal ring (left) ⟹ simple

**Proof.**  Fully semiprime rings are fully idempotent: every proper two-sided ideal satisfies
`I * I = I` (`mul_self_eq_of_P_16`).  In a left fir every left ideal, in particular every
two-sided ideal, is free as a left module, so by
`FreeIdempotentIdeal.eq_bot_or_eq_top` (a free idempotent two-sided ideal is `0` or `R`) the only
two-sided ideals are `0` and `R`.  A fir has invariant basis number, hence is nontrivial, so `R`
is simple.

Only the "every two-sided ideal is free as a left module" part of `P_93.left` is used, plus
nontriviality.  No literature source is known; the free-module argument is the one behind Cohn's remark that a fir has no nontrivial
idempotent ideals.
-/

variable {R : Type u} [Ring R]

/-- A ring that is nontrivial, fully idempotent on proper two-sided ideals and all of whose
two-sided ideals are free left modules is simple. -/
theorem isSimpleRing_of_free_of_P_16 [Nontrivial R] (h16 : P_16 R)
    (hfree : ∀ I : Ideal R, Module.Free R I) : IsSimpleRing R := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J => ?_
  by_cases hJ : J = ⊤
  · exact Or.inr hJ
  have hI : J.asIdeal ≠ ⊤ := fun h => hJ <| (TwoSidedIdeal.one_mem_iff J).mp <| by
    rw [← TwoSidedIdeal.mem_asIdeal, h]; exact Submodule.mem_top
  have := hfree J.asIdeal
  have hsq := mul_self_eq_of_P_16 h16 J.asIdeal hI
  rcases FreeIdempotentIdeal.eq_bot_or_eq_top (I := J.asIdeal) hsq.ge with h | h
  · refine Or.inl (eq_bot_iff.mpr fun x hx => ?_)
    have : x ∈ J.asIdeal := (TwoSidedIdeal.mem_asIdeal).mpr hx
    rw [h, Submodule.mem_bot] at this
    rw [this]; exact (⊥ : TwoSidedIdeal R).zero_mem
  · exact absurd h hI

/-- **T_100803** (matching `T_100803/LOG.yaml`, side codes `0:16 ∧ 2:93 ⟹ 0:3`):
*fully semiprime ∧ left free ideal ring ⟹ simple.* -/
@[dart_ring_theorem]
theorem T_100803 : P_16 R ∧ P_93.left R → P_3 R := by
  rintro ⟨h16, hfree, hibn⟩
  have : InvariantBasisNumber R := hibn
  exact isSimpleRing_of_free_of_P_16 h16 hfree

/-- **T_100803, right-handed mirror** (side codes `0:16 ∧ 3:93 ⟹ 0:3`). -/
theorem T_100803_right : P_16 R ∧ P_93.right R → P_3 R := by
  rintro ⟨h16, h93⟩
  exact (SymmetricRingProperty.symmetric_iff R P_3).mpr (T_100803 ⟨P_16.symmetric h16, h93⟩)

end DartLean
