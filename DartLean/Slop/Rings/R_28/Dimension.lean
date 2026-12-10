module

public import DartLean.Slop.Rings.R_28.Def
public import DartLean.Slop.OreExtension.DiffPolyUniformDimension
public import DartLean.Slop.RingTheorems.T_571
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.ChainConditions.UdimRingEquiv
public import DartLean.Slop.OreExtension.DSimpleSemiprime
public import DartLean.Slop.OreExtension.DifferentialPolynomialSimple
public import DartLean.Slop.OreExtension.DSimpleNonsingular

@[expose] public section

universe u

namespace DartLean

/-- **`#R_28 prm = #prm.k`** (DART `DIM_000003`): the differential polynomial ring `k[x; d]` is
`ℕ →₀ k` as a set, and `k` is infinite (a nontrivial `ℚ`-algebra). -/
@[dart_ring_fact]
theorem R_28_card_eq (prm : R_28.Param.{u}) : Cardinal.mk (R_28 prm) = Cardinal.mk prm.k := by
  change Cardinal.mk (ℕ →₀ prm.k) = _
  have : Infinite prm.k := inferInstance
  rw [Cardinal.mk_finsupp_lift_of_infinite']
  simp only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
  exact max_eq_right (Cardinal.aleph0_le_mk prm.k)

/-! ### Uniform dimension

`DiffPoly.udim_eq_coeff` computes `udim k[x; d] = udim k` for a **left nonsingular** `k`.  When
`R_28.Param` asked for `k` simple, that hypothesis was free (`T_571_left`).  For a `d`-simple
`ℚ`-algebra it is needed **only when `udim k < ∞`**, and there it is *equivalent* to DaRT's
claim:

* `k` is semiprime (Posner; `RingDerivation.semiprime_of_dSimple`).
* If `udim R < ∞` then `k` is left nonsingular: `R` is simple, hence left nonsingular, so finite
  `udim R` gives ACC on left annihilators of `R`, which passes to the subring `k`, and
  Mewborn–Winton + semiprime gives `Z(k) = 0` (`isLeftNonsingular_of_injective`).
* Hence `udim R = udim k ↔ udim k = ∞ ∨ Z(k) = 0` (`R_28_udim_eq_iff`): a `d`-simple `k` with
  `udim k < ∞` and `Z(k) ≠ 0` would have `udim R = ∞ ≠ udim k`.

And the finite case holds: a `d`-simple `ℚ`-algebra of finite left uniform dimension is left
nonsingular (`RingDerivation.isLeftNonsingular_of_dSimple`: `k` maps to a semisimple ring `T`
through its injective hull, the jet `a ↦ ∑ φ(dⁿa/n!) Xⁿ` embeds `k` in the left Noetherian ring
`T⟦X⟧`, so `k` has ACC on left annihilators, and is semiprime).  Hence `R_28_udim_eq`. -/

/-- The coefficient ring of every member of the `R_28` family is **semiprime** (Posner). -/
theorem R_28.semiprime_k (prm : R_28.Param.{u}) (a : prm.k) (ha : ∀ r : prm.k, a * r * a = 0) :
    a = 0 :=
  prm.d.semiprime_of_dSimple prm.dSimple a ha

/-- If `k[x; d]` has finite left uniform dimension then `k` is left nonsingular. -/
theorem R_28.isLeftNonsingular_k_of_udim_R_ne_top (prm : R_28.Param.{u})
    (h : udim (R_28 prm) (R_28 prm) ≠ ⊤) : IsLeftNonsingular prm.k :=
  isLeftNonsingular_of_injective (R_28.C prm) (R_28.C_injective prm)
    (T_571_left (DiffPoly.isSimpleRing_of_dSimple prm.d prm.dSimple prm.not_inner)) (by rwa [Ne, udim_eq_top_iff, not_not] at h) (R_28.semiprime_k prm)

/-- If `k[x; d]` has finite right uniform dimension then `k` is right nonsingular. -/
theorem R_28.isLeftNonsingular_k_op_of_udim_R_op_ne_top (prm : R_28.Param.{u})
    (h : udim (R_28 prm)ᵐᵒᵖ (R_28 prm)ᵐᵒᵖ ≠ ⊤) : IsLeftNonsingular prm.kᵐᵒᵖ := by
  have : IsSimpleRing (R_28 prm) :=
    DiffPoly.isSimpleRing_of_dSimple prm.d prm.dSimple prm.not_inner
  refine isLeftNonsingular_of_injective (RingHom.op (R_28.C prm))
    (fun a b hab => MulOpposite.unop_injective (R_28.C_injective prm
      (MulOpposite.op_injective hab)))
    (T_571_left (inferInstance : IsSimpleRing (R_28 prm)ᵐᵒᵖ))
    (by rwa [Ne, udim_eq_top_iff, not_not] at h) fun a ha => ?_
  refine MulOpposite.unop_injective (R_28.semiprime_k prm a.unop fun r => ?_)
  have := ha (MulOpposite.op r)
  apply_fun MulOpposite.unop at this
  simpa [mul_assoc] using this

/-- The coefficient ring of every member of the `R_28` family with **finite** left uniform
dimension is left nonsingular (`RingDerivation.isLeftNonsingular_of_dSimple`).  By
`R_28_udim_eq_iff` this is exactly DaRT's claim `udim k[x; d] = udim k`. -/
theorem R_28.isLeftNonsingular_k_of_udim_ne_top (prm : R_28.Param.{u})
    (h : udim prm.k prm.k ≠ ⊤) : IsLeftNonsingular prm.k :=
  prm.d.isLeftNonsingular_of_dSimple prm.dSimple (by rwa [Ne, udim_eq_top_iff, not_not] at h)

/-- The right-handed version: `kᵐᵒᵖ` is `d.op`-simple, so the same theorem applies. -/
theorem R_28.isLeftNonsingular_k_op_of_udim_ne_top (prm : R_28.Param.{u})
    (h : udim prm.kᵐᵒᵖ prm.kᵐᵒᵖ ≠ ⊤) : IsLeftNonsingular prm.kᵐᵒᵖ :=
  prm.d.op.isLeftNonsingular_of_dSimple (prm.d.op_dSimple prm.dSimple)
    (by rwa [Ne, udim_eq_top_iff, not_not] at h)

/-- The left uniform dimension of the differential polynomial ring is that of its
coefficient ring, when the latter is left nonsingular. The value can be infinite. -/
theorem R_28_udim_eq_of_isLeftNonsingular (prm : R_28.Param.{u})
    (hn : IsLeftNonsingular prm.k) :
    udim (R_28 prm) (R_28 prm) = udim prm.k prm.k :=
  DiffPoly.udim_eq_coeff prm.d hn

/-- The right uniform dimension is the left calculation for the opposite coefficient ring. -/
theorem R_28_udim_op_eq_of_isLeftNonsingular (prm : R_28.Param.{u})
    (hn : IsLeftNonsingular prm.kᵐᵒᵖ) :
    udim (R_28 prm)ᵐᵒᵖ (R_28 prm)ᵐᵒᵖ = udim prm.kᵐᵒᵖ prm.kᵐᵒᵖ := by
  change udim (DiffPoly prm.d)ᵐᵒᵖ (DiffPoly prm.d)ᵐᵒᵖ = _
  rw [← udim_ringEquiv (DiffPoly.oppositeEquiv prm.d)]
  exact DiffPoly.udim_eq_coeff prm.d.op hn

/-- **DaRT's left `udim` claim is equivalent to nonsingularity in the finite case**:
`udim k[x; d] = udim k` iff `udim k = ∞` or `k` is left nonsingular. -/
theorem R_28_udim_eq_iff (prm : R_28.Param.{u}) :
    udim (R_28 prm) (R_28 prm) = udim prm.k prm.k ↔
      udim prm.k prm.k = ⊤ ∨ IsLeftNonsingular prm.k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hk : udim prm.k prm.k = ⊤
    · exact Or.inl hk
    · exact Or.inr (R_28.isLeftNonsingular_k_of_udim_R_ne_top prm (h ▸ hk))
  · rcases h with h | h
    · rw [h]
      exact top_le_iff.mp (h ▸ DiffPoly.coeff_udim_le prm.d)
    · exact R_28_udim_eq_of_isLeftNonsingular prm h

/-- The right-handed `R_28_udim_eq_iff`. -/
theorem R_28_udim_op_eq_iff (prm : R_28.Param.{u}) :
    udim (R_28 prm)ᵐᵒᵖ (R_28 prm)ᵐᵒᵖ = udim prm.kᵐᵒᵖ prm.kᵐᵒᵖ ↔
      udim prm.kᵐᵒᵖ prm.kᵐᵒᵖ = ⊤ ∨ IsLeftNonsingular prm.kᵐᵒᵖ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hk : udim prm.kᵐᵒᵖ prm.kᵐᵒᵖ = ⊤
    · exact Or.inl hk
    · exact Or.inr (R_28.isLeftNonsingular_k_op_of_udim_R_op_ne_top prm (h ▸ hk))
  · rcases h with h | h
    · rw [h]
      change udim (DiffPoly prm.d)ᵐᵒᵖ (DiffPoly prm.d)ᵐᵒᵖ = ⊤
      rw [← udim_ringEquiv (DiffPoly.oppositeEquiv prm.d)]
      exact top_le_iff.mp (h ▸ DiffPoly.coeff_udim_le prm.d.op)
    · exact R_28_udim_op_eq_of_isLeftNonsingular prm h

/-- `R_28_udim_eq_of_isLeftNonsingular` for a simple coefficient ring. -/
theorem R_28_udim_eq_of_isSimpleRing (prm : R_28.Param.{u}) [IsSimpleRing prm.k] :
    udim (R_28 prm) (R_28 prm) = udim prm.k prm.k :=
  R_28_udim_eq_of_isLeftNonsingular prm (T_571_left (show IsSimpleRing prm.k from inferInstance))

/-- `R_28_udim_op_eq_of_isLeftNonsingular` for a simple coefficient ring. -/
theorem R_28_udim_op_eq_of_isSimpleRing (prm : R_28.Param.{u}) [IsSimpleRing prm.k] :
    udim (R_28 prm)ᵐᵒᵖ (R_28 prm)ᵐᵒᵖ = udim prm.kᵐᵒᵖ prm.kᵐᵒᵖ :=
  R_28_udim_op_eq_of_isLeftNonsingular prm (T_571_left (inferInstance : IsSimpleRing prm.kᵐᵒᵖ))

/-- **`udim k[x; d] = udim k`** (DaRT's left uniform dimension claim for `RING_000028`), for every
member of the family; the value may be `⊤`. -/
@[dart_ring_fact]
theorem R_28_udim_eq (prm : R_28.Param.{u}) :
    udim (R_28 prm) (R_28 prm) = udim prm.k prm.k := by
  refine (R_28_udim_eq_iff prm).mpr ?_
  by_cases hk : udim prm.k prm.k = ⊤
  · exact Or.inl hk
  · exact Or.inr (R_28.isLeftNonsingular_k_of_udim_ne_top prm hk)

/-- **`udim k[x; d] = udim k` on the right.** -/
@[dart_ring_fact]
theorem R_28_udim_op_eq (prm : R_28.Param.{u}) :
    udim (R_28 prm)ᵐᵒᵖ (R_28 prm)ᵐᵒᵖ = udim prm.kᵐᵒᵖ prm.kᵐᵒᵖ := by
  refine (R_28_udim_op_eq_iff prm).mpr ?_
  by_cases hk : udim prm.kᵐᵒᵖ prm.kᵐᵒᵖ = ⊤
  · exact Or.inl hk
  · exact Or.inr (R_28.isLeftNonsingular_k_op_of_udim_ne_top prm hk)

end DartLean
