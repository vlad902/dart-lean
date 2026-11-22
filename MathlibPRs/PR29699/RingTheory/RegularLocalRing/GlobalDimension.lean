/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import MathlibPRs.PR29534.RingTheory.RegularLocalRing.GlobalDimension
public import MathlibPRs.PR31999.RingTheory.GlobalDimension

/-!

# Global Dimension of Regular Ring is equal to Krull Dimension

Delta of mathlib4 PR #29699 on top of PR #29534's
`Mathlib/RingTheory/RegularLocalRing/GlobalDimension.lean`.
-/

@[expose] public section

universe u v

variable {R : Type u} [CommRing R]

open IsLocalRing CategoryTheory

variable (R) in
theorem IsRegularRing.globalDimension_eq_ringKrullDim [Small.{v} R] [IsRegularRing R] :
    globalDimension.{v} R = ringKrullDim R := by
  rcases subsingleton_or_nontrivial R with sub|ntr
  · rw [(globalDimension_eq_bot_iff R).mpr sub, ringKrullDim_eq_bot_of_subsingleton]
  · rw [globalDimension_eq_iSup_loclization_maximal]
    have := nonempty_subtype.mpr (Ideal.exists_maximal R)
    let f := fun (x : Subtype (Ideal.IsMaximal (α := R))) ↦ x.val.height
    have bdd : BddAbove (Set.range f) := by
      use ⊤
      simp [mem_upperBounds]
    rw [← Ideal.sup_isMaximal_height_eq_ringKrullDim, iSup_subtype', WithBot.coe_iSup bdd]
    apply le_antisymm
    · simp only [iSup_le_iff]
      intro p
      have : Small.{v} (Localization.AtPrime p.asIdeal) :=
        small_of_surjective Localization.mkHom_surjective
      rw [IsRegularLocalRing.globalDimension_eq_ringKrullDim.{u, v} (Localization.AtPrime p.asIdeal),
        IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal]
      exact le_iSup (fun i ↦ (f i : WithBot ℕ∞)) ⟨p.asIdeal, p.isMaximal⟩
    · simp only [iSup_le_iff]
      intro ⟨p, hp⟩
      have : Small.{v} (Localization.AtPrime p) :=
        small_of_surjective Localization.mkHom_surjective
      simp only [f, ← IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p),
        ← IsRegularLocalRing.globalDimension_eq_ringKrullDim.{u, v} (Localization.AtPrime p)]
      exact le_iSup (fun (p : MaximalSpectrum R) ↦ globalDimension (Localization.AtPrime p.asIdeal))
        ⟨p, hp⟩
