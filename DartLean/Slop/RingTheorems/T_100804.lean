module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.Modules.FreeIdempotentIdeal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100804` — subdirectly irreducible ∧ free ideal ring (left) ⟹ simple

**Proof.**  Let `H` be the monolith (the nonzero two-sided ideal contained in every nonzero
two-sided ideal).  In a left fir `H` is free as a left module; a basis vector `e` of `H` has zero
left annihilator, so `e * e ≠ 0` and `H * H ≠ 0` (`FreeIdempotentIdeal.mul_ne_bot`).  `H * H` is a
nonzero two-sided ideal, so `H ≤ H * H`, and `FreeIdempotentIdeal.eq_bot_or_eq_top` (a
free idempotent two-sided ideal is `0` or `R`) gives `H = R`.  Every nonzero ideal contains `H`,
so `R` is simple (nontrivial since a fir has invariant basis number).

Only "the monolith is free as a left module" is used from `P_93.left`, plus nontriviality; in
particular no "left fir ⟹ domain" step is needed.  No literature
source is known.
-/

variable {R : Type u} [Ring R]

/-- A nontrivial subdirectly irreducible ring whose monolith is free as a left module is
simple. -/
theorem isSimpleRing_of_P_178_of_free [Nontrivial R] (H : TwoSidedIdeal R) (hH : H ≠ ⊥)
    (hmin : ∀ J : TwoSidedIdeal R, J ≠ ⊥ → H ≤ J) [Module.Free R H.asIdeal] :
    IsSimpleRing R := by
  have hH' : H.asIdeal ≠ ⊥ := fun h => hH (eq_bot_iff.mpr fun x hx => by
    have : x ∈ H.asIdeal := TwoSidedIdeal.mem_asIdeal.mpr hx
    rw [h, Submodule.mem_bot] at this
    rw [this]; exact (⊥ : TwoSidedIdeal R).zero_mem)
  have hsq := FreeIdempotentIdeal.mul_ne_bot hH'
  have hK : (H.asIdeal * H.asIdeal).toTwoSided ≠ ⊥ := fun h => hsq (eq_bot_iff.mpr fun x hx => by
    have : x ∈ (H.asIdeal * H.asIdeal).toTwoSided := by
      rw [← TwoSidedIdeal.mem_asIdeal, Ideal.asIdeal_toTwoSided]; exact hx
    rw [h] at this
    exact (Submodule.mem_bot R).mpr this)
  have hle : H.asIdeal ≤ H.asIdeal * H.asIdeal := fun x hx => by
    have := hmin _ hK (TwoSidedIdeal.mem_asIdeal.mp hx)
    rwa [← TwoSidedIdeal.mem_asIdeal, Ideal.asIdeal_toTwoSided] at this
  have hHtop : H = ⊤ := by
    rcases FreeIdempotentIdeal.eq_bot_or_eq_top hle with h | h
    · exact absurd h hH'
    · exact (TwoSidedIdeal.one_mem_iff H).mp (TwoSidedIdeal.mem_asIdeal.mp (h ▸ Submodule.mem_top))
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J => ?_
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · exact Or.inr (top_le_iff.mp (hHtop ▸ hmin J hJ))

/-- **T_100804** (matching `T_100804/LOG.yaml`, side codes `0:178 ∧ 2:93 ⟹ 0:3`):
*subdirectly irreducible ∧ left free ideal ring ⟹ simple.* -/
@[dart_ring_theorem]
theorem T_100804 : P_178 R ∧ P_93.left R → P_3 R := by
  rintro ⟨⟨H, hH, hmin⟩, hfree, hibn⟩
  have : InvariantBasisNumber R := hibn
  have := hfree H.asIdeal
  exact isSimpleRing_of_P_178_of_free H hH hmin

/-- **T_100804, right-handed mirror** (side codes `0:178 ∧ 3:93 ⟹ 0:3`). -/
theorem T_100804_right : P_178 R ∧ P_93.right R → P_3 R := by
  rintro ⟨h178, h93⟩
  exact (SymmetricRingProperty.symmetric_iff R P_3).mpr (T_100804 ⟨P_178.symmetric h178, h93⟩)

end DartLean
