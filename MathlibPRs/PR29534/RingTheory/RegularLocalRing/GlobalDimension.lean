/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import MathlibPRs.PR29557.RingTheory.RegularLocalRing.GlobalDimension
public import MathlibPRs.PR29558.RingTheory.GlobalDimension

/-!

# Global Dimension of Regular Local Ring is equal to Krull Dimension

Delta of mathlib4 PR #29534 on top of PR #29557's
`Mathlib/RingTheory/RegularLocalRing/GlobalDimension.lean`.
-/

@[expose] public section

universe u v

variable {R : Type u} [CommRing R]

open IsLocalRing CategoryTheory

variable (R) in
theorem IsRegularLocalRing.globalDimension_eq_ringKrullDim [Small.{v} R] [IsRegularLocalRing R] :
    globalDimension.{v} R = ringKrullDim R := by
  rw [globalDimension_eq_sup_projectiveDimension_finite]
  have depth_eq : depth (ModuleCat.of R (Shrink.{v, u} R)) = ringKrullDim R := by
    rw [(isCohenMacaulayLocalRing_def R).mp isCohenMacaulayLocalRing_of_isRegularLocalRing]
    exact WithBot.coe_inj.mpr (Ideal.depth_shrink (maximalIdeal R))
  apply le_antisymm
  · simp only [iSup_le_iff]
    intro M hM
    rcases subsingleton_or_nontrivial M with sub|ntr
    · simp [(projectiveDimension_eq_bot_iff M).mpr (ModuleCat.isZero_iff_subsingleton.mpr sub)]
    · have finM := projectiveDimension_ne_top_of_isRegularLocalRing M
      have eq : projectiveDimension M + depth M = ringKrullDim R := by
        rw [← depth_eq, AuslanderBuchsbaum M finM]
      simpa [← eq] using WithBot.le_self_add WithBot.coe_ne_bot _
  · have : Small.{v} (ResidueField R) := small_of_surjective IsLocalRing.residue_surjective
    let k := (ModuleCat.of R (Shrink.{v} (ResidueField R)))
    have : Module.Finite R k := inferInstance
    have fink := projectiveDimension_ne_top_of_isRegularLocalRing k
    have eq : projectiveDimension k + depth k = ringKrullDim R := by
      rw [← depth_eq, AuslanderBuchsbaum k fink]
    have eq0 : depth k = 0 := by
      apply (ModuleCat.depth_eq_zero_iff_nontrivial_linearMap _ _).mpr
      use LinearMap.id, 0
      exact LinearMap.ne_zero_of_injective fun ⦃_ _⦄ a ↦ a
    simpa [← eq, eq0] using! le_iSup₂ (f := fun (M : ModuleCat.{v} R) (_ : Module.Finite R M) ↦ projectiveDimension M) k ‹Module.Finite R k›
