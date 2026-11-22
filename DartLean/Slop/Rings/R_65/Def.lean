module

public import DartLean.Slop.Rings.R_89.P_169
public import DartLean.Slop.Rings.R_158.Properties

@[expose] public section

open Polynomial

namespace DartLean

/-! # DART `RING_000065`: `ℚ[x, y]_{(x,y)}/(x² − y³)`

Localizing and quotienting commute (`S⁻¹(A/I) ≅ (S⁻¹A)/(S⁻¹I)`), so DART's
"localize `ℚ[x, y]` at `(x, y)`, then kill `x² − y³`" is the same ring as "kill `x² − y³` first,
then localize at the image of `(x, y)`". The quotient `ℚ[x, y]/(x² − y³)` is DART's
`RING_000089`, already formalized here as the subalgebra `R_89 = ℚ[t², t³] ⊆ ℚ[t]`
(`x ↦ t³`, `y ↦ t²`), and the image of `(x, y)` is the cusp `m_89` — the maximal ideal of
elements with vanishing constant term. So

  `R_65 := (ℚ[t², t³])_{m_89}`,

the local ring of the cuspidal cubic at its singular point. Its properties all descend from
`R_89`: it is a Noetherian local domain of Krull dimension `1`, and countable. -/

/-- DART `RING_000065`, the local ring of the cuspidal cubic `x² = y³` at the cusp. -/
@[implicit_reducible]
noncomputable def R_65 := Localization.AtPrime m_89

noncomputable instance : CommRing R_65 := by unfold R_65; infer_instance

theorem isDomain_localization_m_89 : IsDomain (Localization.AtPrime m_89) := inferInstance

instance R_65_isDomain : IsDomain R_65 := isDomain_localization_m_89

instance : Nontrivial R_65 := R_65_isDomain.toNontrivial

theorem isLocalRing_localization_m_89 : IsLocalRing (Localization.AtPrime m_89) := inferInstance

instance R_65_isLocalRing : IsLocalRing R_65 := isLocalRing_localization_m_89

/-- Localizations of Noetherian rings are Noetherian; `ℚ[t², t³]` is Noetherian by the Hilbert
basis theorem (`R_89_noetherian`). -/
theorem isNoetherianRing_localization_m_89 : IsNoetherianRing (Localization.AtPrime m_89) :=
  IsLocalization.isNoetherianRing (Ideal.primeCompl m_89) (Localization.AtPrime m_89)
    R_89_noetherian

instance R_65_isNoetherianRing : IsNoetherianRing R_65 := isNoetherianRing_localization_m_89

/-- The localization map `ℚ[t², t³] → R_65`. -/
noncomputable def ι_65 : R_89 →+* Localization.AtPrime m_89 :=
  algebraMap R_89 (Localization.AtPrime m_89)

theorem ι_65_injective : Function.Injective ι_65 :=
  IsLocalization.injective (M := Ideal.primeCompl m_89) (Localization.AtPrime m_89)
    (Ideal.primeCompl_le_nonZeroDivisors m_89)

/-! ### `R_65` is not a field

`t²` lies in the cusp `m_89`, so it stays a nonunit after localizing, while remaining nonzero. -/

/-- The class of `t²` (equivalently `y`) in `ℚ[t², t³]`. -/
noncomputable def y_65 : R_89 := ⟨X ^ 2, X_pow_mem_R_89 (by omega)⟩

theorem y_65_mem_m_89 : y_65 ∈ m_89 := by
  rw [mem_m_89]
  simp [y_65]

theorem y_65_ne_zero : y_65 ≠ 0 := by
  intro h
  have h1 : (X : ℚ[X]) ^ 2 = 0 := congrArg Subtype.val h
  exact pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℚ)) h1

theorem not_isField_localization_m_89 : ¬ IsField (Localization.AtPrime m_89) := by
  rintro ⟨-, -, h⟩
  have h0 : ι_65 y_65 ≠ 0 := fun hz ↦ y_65_ne_zero (ι_65_injective (by rw [hz, map_zero]))
  obtain ⟨b, hb⟩ := h h0
  have hunit : IsUnit (algebraMap R_89 (Localization.AtPrime m_89) y_65) :=
    IsUnit.of_mul_eq_one b hb
  rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m_89) m_89 y_65] at hunit
  exact hunit y_65_mem_m_89

theorem R_65_not_isField : ¬ IsField R_65 := not_isField_localization_m_89

/-! ### Krull dimension `1` -/

/-! ### Subsets DART records -/

/-! ### Countability -/

theorem countable_R_89 : Countable R_89 := by
  have : Countable (Polynomial ℚ) := DartLean.R_158.countable_polynomial_rat
  infer_instance

/-- Every element of a localization is `a/s`, so `R_65` is a quotient of `R_89 × (R_89 ∖ m)`. -/
theorem countable_localization_m_89 : Countable (Localization.AtPrime m_89) := by
  have h89 : Countable R_89 := countable_R_89
  refine Function.Surjective.countable
    (f := fun p : R_89 × (Ideal.primeCompl m_89) ↦
      IsLocalization.mk' (Localization.AtPrime m_89) p.1 p.2) ?_
  intro z
  obtain ⟨p, hp⟩ := IsLocalization.mk'_surjective (Ideal.primeCompl m_89) z
  exact ⟨p, hp⟩

theorem R_65_countable : Countable R_65 := countable_localization_m_89

attribute [dart_ring] R_65

end DartLean
