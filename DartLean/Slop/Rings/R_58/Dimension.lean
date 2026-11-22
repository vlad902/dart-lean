module

public import DartLean.Slop.Rings.R_58.Properties
public import DartLean.Slop.Rings.R_58.Def
public import DartLean.RingTheorems.T_161
public import DartLean.RingTheorems.T_208
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Dimensions of `RING_000058` (`R_15 / finite rank`) -/

namespace DartLean

/-- DART's `DIM_000002` (composition length) for `RING_000058` (a simple, non-Artinian, von
Neumann regular ring): `∞`.  `R_58` is simple (`P_3_R_58`) but not semisimple (`not_P_5_R_58`); were
it Artinian it would be simple Artinian (`T_208`), hence semisimple (`T_161`). -/
@[dart_ring_fact]
theorem R_58_length_eq : Module.length R_58 R_58 = ⊤ :=
  length_self_eq_top fun hA => not_P_5_R_58 (T_161 (T_208.mpr ⟨P_3_R_58, hA⟩))

/-- DART's `DIM_000002` (composition length) for `RING_000058`, **right** value: `∞`.
`P_3` (simple) and `P_5` (semisimple) are both symmetric, so the left-hand argument mirrors. -/
@[dart_ring_fact]
theorem R_58_length_op_eq : Module.length R_58ᵐᵒᵖ R_58ᵐᵒᵖ = ⊤ :=
  length_self_eq_top (R := R_58ᵐᵒᵖ) fun hA =>
    not_P_5_R_58 ((SymmetricRingProperty.symmetric_iff R_58 P_5).mpr
      (T_161 (T_208.mpr ⟨(SymmetricRingProperty.symmetric_iff R_58 P_3).mp P_3_R_58, hA⟩)))

/-- **Cardinality of `RING_000058`**: `𝔠`.  Upper bound: `R_58` is a quotient of `R_15`, of
cardinality `𝔠`; lower bound: the `𝔠` many pairwise orthogonal nonzero idempotents `R_58.Max.e`
(indexed by `ℕ → Bool`) are pairwise distinct. -/
@[dart_ring_fact]
theorem R_58_card_eq : Cardinal.mk R_58 = Cardinal.continuum := by
  refine le_antisymm
    ((Cardinal.mk_le_of_surjective R_58.mk_surjective).trans R_15_card_eq.le) ?_
  have hinj : Function.Injective R_58.Max.e := by
    intro x y hxy
    by_contra hne
    have h1 := R_58.Max.orthogonalIdempotents_e.idem x
    have h2 := R_58.Max.orthogonalIdempotents_e.ortho hne
    have h3 : R_58.Max.e x * R_58.Max.e y = 0 := h2
    rw [← hxy] at h3
    exact R_58.Max.e_ne_zero x (by rw [← h1.eq]; exact h3)
  have := Cardinal.mk_le_of_injective hinj
  rwa [show Cardinal.mk (ℕ → Bool) = Cardinal.continuum by simp] at this

/-! ## `RING_000058` (`R_15 / finite rank`): global dimension `≥ 2` on both sides

ZFC lower bound: `R_58` is neither left nor right hereditary (`not_P_70_left_R_58`,
`not_P_70_right_R_58`, via the Boolean family of block projections and Osofsky's ultrafilter
ideal).  The exact value is `n + 1` when `2^ℵ₀ = ℵₙ` (B. L. Osofsky, *Homological dimension and
cardinality*, Trans. Amer. Math. Soc. 151 (1970) 641–649, Theorem A and Prop. 5, plus the upper
bound of B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32 (1968)
315–322), so it is independent of ZFC. -/

/-- **`2 ≤ l.gl.dim R_58`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_58 : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_58 :=
  two_le_globalDimension_of_not_P_70_left not_P_70_left_R_58

/-- **`2 ≤ r.gl.dim R_58`** (ZFC lower bound; the exact value depends on the continuum). -/
theorem two_le_globalDimension_R_58_op : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_58ᵐᵒᵖ :=
  two_le_globalDimension_op_of_not_P_70_right not_P_70_right_R_58

end DartLean
