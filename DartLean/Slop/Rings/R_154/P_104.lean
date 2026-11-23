module

public import DartLean.Slop.Divisibility.BezoutDistributive
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.Rings.R_154.P_67

@[expose] public section

namespace DartLean

open Complex R_154 GaussApprox

/-! # `RING_000154` is a distributive ring

The left-ideal lattice of `R_154` is the ordinal sum of two distributive pieces glued along `M`:

* below `M` it is a **chain** — any two left ideals inside `M` are comparable, because their
  elements' `v`-coordinates are comparable in the valuation ring `V₁` and `ℤ[i]` is dense in `V₁`
  (`span_comparable_of_mem_Mideal`);
* above `M` it is the ideal lattice of `V = V₁ ∩ V₂`, which is **Bézout**, hence distributive
  (`inf_sup_le_of_isBezout`).

Every mixed case is trivial: `L ⊆ M` and `M ⊆ L'` are automatically comparable, so a triple with
one ideal on each side always has one of the two absorbing inclusions.  This is the standard
argument that an ordinal sum of distributive lattices is distributive, specialised to the one
dichotomy `le_Mideal_or_Mideal_le`. -/

/-- **The left ideals inside `M` form a chain.** -/
theorem le_or_le_of_le_Mideal {A B : Ideal R_154} (hA : A ≤ Mideal) (hB : B ≤ Mideal) :
    A ≤ B ∨ B ≤ A := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨z, hzA, hzB⟩ := Set.not_subset.mp h1
  obtain ⟨z', hz'B, hz'A⟩ := Set.not_subset.mp h2
  rcases span_comparable_of_mem_Mideal (hA hzA) (hB hz'B) with h | h
  · exact hzB ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz'B))
      (h (Ideal.mem_span_singleton_self z)))
  · exact hz'A ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzA))
      (h (Ideal.mem_span_singleton_self z')))

end DartLean
