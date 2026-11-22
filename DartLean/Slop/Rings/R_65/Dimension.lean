module

public import DartLean.Slop.Rings.R_65.Def
public import DartLean.Slop.Rings.R_65.Properties

@[expose] public section

open Polynomial

namespace DartLean

/-- Krull dimension `1`: the dimension of a localization at a prime is that prime's height, and
`ht m_89 ≤ dim ℚ[t², t³] = 1`; the lower bound is that a domain of dimension `0` is a field. -/
@[dart_ring_fact]
theorem R_65_krullDim_eq : ringClassicalKrullDim R_65 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hupper : ringKrullDim R_65 ≤ 1 := by
    have heq : ringKrullDim R_65 = m_89.height :=
      IsLocalization.AtPrime.ringKrullDim_eq_height m_89 (Localization.AtPrime m_89)
    rw [heq]
    calc (m_89.height : WithBot ℕ∞)
        ≤ ringKrullDim R_89 := Ideal.height_le_ringKrullDim_of_ne_top m_89_isPrime.ne_top
      _ = 1 := ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_89_krullDim_eq)
  refine le_antisymm hupper ?_
  by_contra hlt
  rw [not_le] at hlt
  have h0 : ringKrullDim R_65 ≤ 0 := Order.le_of_lt_succ hlt
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h0
  exact R_65_not_isField Ring.KrullDimLE.isField_of_isDomain

end DartLean
