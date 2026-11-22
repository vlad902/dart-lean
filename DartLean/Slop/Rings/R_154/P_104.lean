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

theorem Mideal_le_of_not_le {X : Ideal R_154} (h : ¬ X ≤ Mideal) : Mideal ≤ X :=
  (le_Mideal_or_Mideal_le X).resolve_left h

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

/-- Above `M`, distributivity is that of the ideal lattice of the Bézout domain `V`. -/
theorem inf_sup_le_of_Mideal_le {I J K : Ideal R_154} (hI : Mideal ≤ I) (hJ : Mideal ≤ J)
    (hK : Mideal ≤ K) : I ⊓ (J ⊔ K) ≤ (I ⊓ J) ⊔ (I ⊓ K) := by
  have : RingHomSurjective (alphaHom) := ⟨alphaHom_surjective⟩
  -- `A ⊓ B` is the image of `I ⊓ J`, because the kernel `M` sits inside both
  have himg : ∀ {X Y : Ideal R_154}, Mideal ≤ Y →
      Ideal.map alphaHom X ⊓ Ideal.map alphaHom Y ≤ Ideal.map alphaHom (X ⊓ Y) := by
    intro X Y hY p hp
    obtain ⟨u, huX, hu⟩ := (Ideal.mem_map_iff_of_surjective _ alphaHom_surjective).mp hp.1
    obtain ⟨u', hu'Y, hu'⟩ := (Ideal.mem_map_iff_of_surjective _ alphaHom_surjective).mp hp.2
    have hker : u - u' ∈ Mideal := by
      rw [Mideal, RingHom.mem_ker, map_sub, hu, hu', sub_self]
    have huY : u ∈ Y := by
      rw [show u = u' + (u - u') by abel]
      exact Submodule.add_mem _ hu'Y (hY hker)
    rw [← hu]
    exact Ideal.mem_map_of_mem alphaHom (Submodule.mem_inf.mpr ⟨huX, huY⟩)
  rintro x ⟨hxI, hxJK⟩
  have hax : alphaHom x ∈
      Ideal.map alphaHom I ⊓ (Ideal.map alphaHom J ⊔ Ideal.map alphaHom K) :=
    ⟨Ideal.mem_map_of_mem _ hxI, by
      rw [← Ideal.map_sup]; exact Ideal.mem_map_of_mem _ hxJK⟩
  have hd := inf_sup_le_of_isBezout (Ideal.map alphaHom I) (Ideal.map alphaHom J)
    (Ideal.map alphaHom K) hax
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hd
  obtain ⟨u, huIJ, hu⟩ := (Ideal.mem_map_iff_of_surjective _ alphaHom_surjective).mp (himg hJ hp)
  obtain ⟨v, hvIK, hv⟩ := (Ideal.mem_map_iff_of_surjective _ alphaHom_surjective).mp (himg hK hq)
  have hrem : x - u - v ∈ Mideal := by
    rw [Mideal, RingHom.mem_ker, map_sub, map_sub, hu, hv, ← hpq]
    abel
  rw [show x = (x - u - v) + u + v by abel]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Ideal.mem_sup_left (Submodule.mem_inf.mpr ⟨hI hrem, hJ hrem⟩)
  · exact Ideal.mem_sup_left huIJ
  · exact Ideal.mem_sup_right hvIK

/-- **`PROP_000104` (distributive) for `RING_000154`**, on the left. -/
@[dart_ring_property]
theorem P_104_left_R_154 : P_104.left R_154 := by
  intro I J K
  refine le_antisymm ?_ (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))
  by_cases hJ : J ≤ Mideal
  · by_cases hK : K ≤ Mideal
    · by_cases hI : I ≤ Mideal
      · rcases le_or_le_of_le_Mideal hJ hK with h | h
        · rw [sup_eq_right.mpr h]; exact le_sup_right
        · rw [sup_eq_left.mpr h]; exact le_sup_left
      · have hMI := Mideal_le_of_not_le hI
        rw [inf_eq_right.mpr (hJ.trans hMI), inf_eq_right.mpr (hK.trans hMI)]
        exact inf_le_right
    · have hMK := Mideal_le_of_not_le hK
      rw [sup_eq_right.mpr (hJ.trans hMK)]
      exact le_sup_right
  · have hMJ := Mideal_le_of_not_le hJ
    by_cases hK : K ≤ Mideal
    · rw [sup_eq_left.mpr (hK.trans hMJ)]
      exact le_sup_left
    · have hMK := Mideal_le_of_not_le hK
      by_cases hI : I ≤ Mideal
      · calc I ⊓ (J ⊔ K) ≤ I := inf_le_left
          _ = I ⊓ J := (inf_eq_left.mpr (hI.trans hMJ)).symm
          _ ≤ (I ⊓ J) ⊔ (I ⊓ K) := le_sup_left
      · exact inf_sup_le_of_Mideal_le (Mideal_le_of_not_le hI) hMJ hMK

/-- **`PROP_000104` (distributive) for `RING_000154`**, on both sides. -/
@[dart_ring_property]
theorem P_104_right_R_154 : P_104.right R_154 := R_154.left_iff_right.mp P_104_left_R_154

end DartLean
