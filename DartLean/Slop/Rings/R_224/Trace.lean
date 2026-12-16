module

public import DartLean.Slop.Rings.R_224.Def
public import DartLean.Slop.Rings.R_125.Properties
public import DartLean.Slop.Divisibility.LeftPIRCoherent
public import DartLean.Slop.FPF.RestrictedProduct
public import DartLean.Slop.Localization.FractionStar

@[expose] public section

/-! # The trace condition for the Herbera–Menal restricted product -/

namespace DartLean.R_224

open R_125

/-- Finitely many fractions have a common left denominator from the coefficient ring. -/
theorem exists_left_denominator {ι : Type*} [Finite ι] (x : ι → Frac) :
    ∃ d : coefficientRing, d ≠ 0 ∧ ∀ j, (d : Frac) * x j ∈ coefficientRing := by
  let := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := LeftPIRCoherent.exists_common_denom Finset.univ x
  refine ⟨coefficientEquiv s, ?_, fun j => ?_⟩
  · exact fun hz => nonZeroDivisors.coe_ne_zero s (coefficientEquiv.injective (hz.trans
      (map_zero coefficientEquiv).symm))
  · obtain ⟨r, hr⟩ := hs j (Finset.mem_univ _)
    exact ⟨r, hr.symm⟩

/-- Applying the involution to the common left denominator gives a common right
denominator for the original fractions. -/
theorem exists_right_denominator {ι : Type*} [Finite ι] (x : ι → Frac) :
    ∃ d : coefficientRing, d ≠ 0 ∧ ∀ j, x j * (d : Frac) ∈ coefficientRing := by
  classical
  let : StarRing R_125 := Classical.choice P_163_R_125
  let : StarRing Frac := GoldieQuotient.fractionStarRing
  have hstar (a : R_125) : star (toFrac a) = toFrac (star a) :=
    GoldieQuotient.fractionStarRing_ι a
  obtain ⟨d, hd, hx⟩ := exists_left_denominator (fun j => star (x j))
  let := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := d.property
  refine ⟨coefficientEquiv (star s), ?_, fun j => ?_⟩
  · intro h
    have hz : star s = 0 := coefficientEquiv.injective (h.trans (map_zero coefficientEquiv).symm)
    apply hd
    apply Subtype.ext
    rw [← hs, star_eq_zero.mp hz, map_zero]
    rfl
  · obtain ⟨r, hr⟩ := hx j
    have h := congrArg star hr
    rw [hstar, star_mul, star_star, ← hs, hstar] at h
    exact ⟨star r, h⟩

/-- Herbera–Menal's FPF argument, reduced to their uniform generator condition on
nonzero finitely generated coefficient ideals. -/
theorem left_fpf_of_uniform_trace
    (htrace : ∀ m : ℕ, ∃ n : ℕ, ∀ I : Ideal coefficientRing, I ≠ ⊥ →
      (∃ gen : Fin m → coefficientRing, Ideal.span (Set.range gen) = I) →
      ∃ (f : Fin n → I →ₗ[coefficientRing] coefficientRing) (y : Fin n → I),
        ∑ k, f k (y k) = 1) :
    P_79.left R_224 :=
  P_79_left_of_restrictedProduct_of_uniform_trace coefficientRing
    (fun x => by
      obtain ⟨d, hd, hx⟩ := exists_left_denominator (fun _ : Unit => x)
      exact ⟨d, hd, hx ()⟩)
    (fun _ x => exists_right_denominator x) htrace

end DartLean.R_224
