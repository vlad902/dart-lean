module

public import DartLean.Slop.Dimension.GlobalDimensionOreDescent
public import DartLean.Slop.Localization.OreChart

@[expose] public section

/-! # Global dimension descent through Ore charts -/

namespace DartLean

open OreLocalization

universe u

variable {R : Type u} [Ring R]

namespace OreChart

/-- A chart admitting right fractions is flat as a left module over the source. -/
theorem localization_isFlat {B : Type u} [Ring B] {T : Submonoid R} [OreSet T]
    (c : OreChart T B)
    (h : ∀ b : B, ∃ d : R, IsUnit (c.hom d) ∧ ∃ a : R, b * c.hom d = c.hom a) :
    IsFlat R ((ModuleCat.restrictScalars (numeratorRingHom (S := T))).obj
      (ModuleCat.of (OreLocalization T R) (OreLocalization T R))) := by
  apply isFlat_of_right_denominators
  · intro r s hrs
    have h := congrArg c.equiv hrs
    change c.equiv (numeratorHom r) = c.equiv (numeratorHom s) at h
    exact c.injective (by simpa only [c.equiv_numerator] using h)
  · intro b
    obtain ⟨d, hd, a, ha⟩ := h (c.equiv b)
    refine ⟨d, ?_, a, c.equiv.injective ?_⟩
    · have h' := hd.map c.equiv.symm.toMonoidHom
      have he : c.equiv.symm (c.hom d) = numeratorRingHom (S := T) d :=
        c.equiv.symm_apply_eq.mpr (c.equiv_numerator d).symm
      change IsUnit (c.equiv.symm (c.hom d)) at h'
      rwa [he] at h'
    · rw [map_mul]
      change c.equiv b * c.equiv (numeratorHom d) = c.equiv (numeratorHom a)
      simpa only [c.equiv_numerator] using ha

end OreChart

/-- Improve a global dimension bound by one using a pair of Ore charts with jointly trivial
torsion. Each chart admits right fractions and has the improved bound. -/
theorem globalDimension_le_of_ore_charts [IsNoetherianRing R]
    (n : ℕ) {T U : Submonoid R} {B C : Type u} [Ring B] [Ring C]
    (c : OreChart T B) (c' : OreChart U C)
    (hR : globalDimension.{u} R ≤ (↑(n + 1) : WithBot ℕ∞))
    (hB : globalDimension.{u} B ≤ n) (hC : globalDimension.{u} C ≤ n)
    (hr : ∀ b : B, ∃ d : R, IsUnit (c.hom d) ∧ ∃ a : R, b * c.hom d = c.hom a)
    (hr' : ∀ b : C, ∃ d : R, IsUnit (c'.hom d) ∧ ∃ a : R, b * c'.hom d = c'.hom a)
    (hjoint : ∀ (M : ModuleCat.{u} R) (x : M) (t : T) (s : U),
      (t : R) • x = 0 → (s : R) • x = 0 → x = 0) :
    globalDimension.{u} R ≤ n := by
  let := c.oreSet
  let := c'.oreSet
  exact globalDimension_le_of_ore_localizations n T U hR
    ((globalDimension_eq_of_ringEquiv c.equiv).le.trans hB)
    ((globalDimension_eq_of_ringEquiv c'.equiv).le.trans hC)
    (c.localization_isFlat hr) (c'.localization_isFlat hr') hjoint

end DartLean
