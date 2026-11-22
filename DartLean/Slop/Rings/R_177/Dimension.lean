module

public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Data.Rat.Encodable
public import Mathlib.SetTheory.Cardinal.Continuum
public import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim

@[expose] public section

namespace DartLean

open Cardinal


@[dart_ring_fact]
theorem R_177_card_eq : Cardinal.mk R_177 = 𝔠 := by
  dsimp [R_177]
  rw [Cardinal.mk_arrow]
  simp [Cardinal.aleph0_power_aleph0]

@[dart_ring_fact]
theorem R_177_krullDim_eq : ringClassicalKrullDim R_177 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hmax : ∀ P : Ideal R_177, P.IsPrime → P.IsMaximal := by
    intro P hP
    apply Ideal.Quotient.maximal_of_isField
    have hdom : IsDomain (R_177 ⧸ P) := Ideal.Quotient.isDomain P
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, hy⟩ := R_177_vnreg x
    set a := Ideal.Quotient.mk P x with ha_def
    set b := Ideal.Quotient.mk P y with hb_def
    have hq : a * b * a = a := by
      rw [ha_def, hb_def, ← map_mul, ← map_mul, hy]
    have hq' : a * (b * a) = a * 1 := by rw [← mul_assoc, hq, mul_one]
    have hne : a ≠ 0 := ha
    have hba : b * a = 1 := mul_left_cancel₀ hne hq'
    exact ⟨b, by rw [mul_comm]; exact hba⟩
  have : Ring.KrullDimLE 0 R_177 := Ring.KrullDimLE.mk₀ hmax
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance

section

/-! ## `RING_000177` (`∏_ℕ ℚ`): global dimension `≥ 2` on both sides

ZFC lower bound (`two_le_globalDimension_pi`): the coordinate indicators `1_S` form a `Set ℕ`-indexed
Boolean family of idempotents, so by B. L. Osofsky, *Homological dimension and cardinality*, Trans.
Amer. Math. Soc. 151 (1970) 641–649, Theorem A at `ℵ₁` (Osofsky's ultrafilter ideal,
`BooleanIdempotents.not_projective`) some left ideal is not projective.  The exact value is `n + 1`
when `2^ℵ₀ = ℵₙ` (op. cit. §3.3), so it is independent of ZFC. -/

/-- **`2 ≤ l.gl.dim R_177`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_177 : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_177 :=
  two_le_globalDimension_pi ℚ

/-- **`2 ≤ r.gl.dim R_177`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_177_op : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_177ᵐᵒᵖ :=
  two_le_globalDimension_pi_op ℚ

end

end DartLean
