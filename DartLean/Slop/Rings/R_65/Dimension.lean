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

/-- DART's `DIM_000003` (cardinality) for `RING_000065` (`ℚ[x,y]_{(x,y)}/(x²-y³)`): **`ℵ₀`**.
Countable by `P_149_R_65`; infinite because the localization map `ι_65 : ℚ[t²,t³] → R_65` is
injective (`ι_65_injective`) and `ℚ[t², t³]` is infinite. -/
@[dart_ring_fact]
theorem R_65_card_eq : Cardinal.mk R_65 = Cardinal.aleph0 := by
  have hc : Countable R_65 := P_149_R_65
  have h89 : Infinite R_89 := R_89_infinite
  have hi : Infinite R_65 := Infinite.of_injective ι_65 ι_65_injective
  exact Cardinal.mk_eq_aleph0 R_65

/-- DART's `DIM_000002` (composition length) for `RING_000065`: `∞`.  `R_65` is a
commutative ring of nonzero Krull dimension (`R_65_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_65_length_eq : Module.length R_65 R_65 = ⊤ := by
  have hnt : Nontrivial R_65 := by unfold R_65; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_65_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000065`, **right** value: `∞`.
`R_65` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_65_length_op_eq : Module.length R_65ᵐᵒᵖ R_65ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_65]; exact R_65_length_eq

end DartLean
