module

public import DartLean.Slop.Rings.R_150.Def
public import DartLean.Slop.Rings.R_105.Subsets
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.RingProperties.P_116.Meta
public import DartLean.Slop.Completion.LinearCompactComplete
public import DartLean.Slop.RingProperties.P_170.Meta

@[expose] public section

/-! # `R_150`: ring-property facts

Proofs of `P_m` facts about `R_150` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_150 : P_1 R_150 := by
  dsimp [P_1, R_150]
  infer_instance

end

section

/-- **`PROP_000100` ("nonzero socle") fails for `RING_000150`, the 10-adic numbers
`ℤ₁₀ ≅ ℤ₂ × ℤ₅`.**  DART's reason is exactly "It is the product of two domains, so has no minimal
ideals" — `socle_prod_eq_bot` plus `soc(ℤ_p) = 0`.  DART records only the left value; `R_150` is
commutative. -/
@[dart_ring_property]
theorem not_P_100_left_R_150 : ¬ P_100.left R_150 :=
  not_P_100_of_socle_eq_bot
    (socle_prod_eq_bot (socle_padicInt_eq_bot 2) (socle_padicInt_eq_bot 5))

end

section

/-- `ℤ_[p]` is a regular ring: a DVR is a Dedekind domain, hence regular (Mathlib instance). -/
theorem P_116_left_padicInt (p : ℕ) [Fact p.Prime] : P_116.{0}.left (PadicInt p) :=
  ⟨⟨⟨mul_comm⟩⟩, (inferInstance : IsRegularRing (PadicInt p))⟩

/-- **The `10`-adic numbers `R_150 = ℤ₂ × ℤ₅` are regular (`PROP_000116`)**: each factor is a
DVR, and regularity is stable under finite products (`MP_5_P_116`). -/
@[dart_ring_property]
theorem P_116_R_150 : P_116 R_150 :=
  RingProperty.left_prod_of_MP_5 MP_5_P_116 (P_116_left_padicInt 2) (P_116_left_padicInt 5)

end

section

/-- `ℤ_[p]` is linearly compact: a complete Noetherian local ring
(`isLinearlyCompact_of_isAdicComplete`). -/
theorem P_170_left_padicInt (p : ℕ) [Fact p.Prime] : P_170.{0}.left (PadicInt p) :=
  (p170_left_iff_isLinearlyCompact _).mpr (isLinearlyCompact_of_isAdicComplete (PadicInt p))

/-- **The `10`-adic numbers `R_150 = ℤ₂ × ℤ₅` are linearly compact (`PROP_000170`, left)**: each
factor is a complete Noetherian local ring, and linear compactness is stable under finite products
(`MP_5_P_170`). -/
@[dart_ring_property]
theorem P_170_left_R_150 : P_170.left R_150 :=
  RingProperty.left_prod_of_MP_5 MP_5_P_170 (P_170_left_padicInt 2) (P_170_left_padicInt 5)

end

end DartLean
