module

public import DartLean.Slop.Rings.R_146.Inter
public import DartLean.Slop.Rings.R_178.Dimension
public import Mathlib.RingTheory.Localization.Cardinality
public import DartLean.Slop.Rings.R_146.P_167
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.KrullDimNilKernel
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000146` has cardinality `𝔠`** (`DIM_000003`).  `R_146 = T ⧸ I` with `T` a subring of
`W₂(F) = RING_000178`, which has cardinality `𝔠`; conversely `R_146 ↠ S = V₁ ∩ V₂`, and `S` has
the same cardinality `𝔠` as its fraction field `F = F₂((t))^alg`. -/
@[dart_ring_fact]
theorem R_146_card_eq (prm : R_146.Param) : Cardinal.mk (R_146 prm) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · refine (mk_le_of_surjective Ideal.Quotient.mk_surjective).trans ?_
    refine (mk_subtype_le _).trans ?_
    exact R_178_card_eq.le
  · rw [← Vamos.card_F₂tbar, IsFractionRing.cardinalMk (R := R_146.S prm) F₂tbar]
    exact mk_le_of_surjective (R_146.Torch.piS_surjective (p := 2) (S := R_146.S prm)
      (M := R_146.M prm) (hM := R_146.smul_mem prm))

namespace R_146

open R_146 R_146.Torch

/-- `T_{V₁}` is not a domain: it has characteristic `4`, so `2 ≠ 0 = 2 · 2`. -/
theorem TV_not_isDomain (prm : R_146.Param) : ¬ IsDomain (TV (p := 2) prm.V₁) := by
  intro h
  have h1 : (1 : F₂tbar) ∉ prm.V₁.nonunits.toAddSubgroup := by
    change (1 : F₂tbar) ∉ prm.V₁.nonunits
    rw [ValuationSubring.mem_nonunits_iff, map_one]; exact lt_irrefl 1
  have := charP_torchRing (p := 2) (S := prm.V₁.toSubring) (M := prm.V₁.nonunits.toAddSubgroup)
    (nonunits_smul_mem prm.V₁) h1
  have h2 : ((2 : ℕ) : TV (p := 2) prm.V₁) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (TV (p := 2) prm.V₁) (2 ^ 2)]; norm_num
  have h4 : ((2 : ℕ) : TV (p := 2) prm.V₁) * ((2 : ℕ) : TV (p := 2) prm.V₁) = 0 := by
    rw [← Nat.cast_mul, CharP.cast_eq_zero_iff (TV (p := 2) prm.V₁) (2 ^ 2)]
    norm_num
  rcases mul_eq_zero.mp h4 with h0 | h0 <;> exact h2 h0

end R_146

open R_146 R_146.Torch in
/-- **`DIM_000005` for `RING_000146`: weak global dimension `∞`.**  The localization at the maximal
ideal `Q_V` is `T_{V₁}` (`R_146.isLocalization_QV`), a uniserial ring of characteristic `4`,
hence a chain ring with zero divisors; Osofsky–Jensen gives it infinite weak global dimension, and
localization does not raise weak global dimension. -/
@[dart_ring_fact]
theorem R_146_weakGlobalDim_eq (prm : R_146.Param) : weakGlobalDim (R_146 prm) = ⊤ := by
  let := (toTV prm).toAlgebra
  have := isLocalization_QV prm
  exact GlobalDimNonReduced.weakGlobalDim_eq_top_of_localization (QV prm).primeCompl
    (GlobalDimNonReduced.weakGlobalDim_eq_top_of_ringEquiv_uniserial
      (IsLocalization.algEquiv (QV prm).primeCompl (Localization.AtPrime (QV prm))
        (TV (p := 2) prm.V₁)).toRingEquiv
      (isUniserial_TV hroot) (TV_not_isDomain prm))

/-- **`DIM_000004` for `RING_000146`: global dimension `∞`** (both sides, `R_146` being
commutative). -/
@[dart_ring_fact]
theorem R_146_globalDimension_eq (prm : R_146.Param) :
    globalDimension.{0} (R_146 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_146_weakGlobalDim_eq prm)

namespace R_146

open R_146 R_146.Torch R_146

/-- `dim T_V = dim V`: `T_V ↠ V` has square-zero kernel. -/
theorem ringKrullDim_TV (V : ValuationSubring F₂tbar) :
    ringKrullDim (TV (p := 2) V) = ringKrullDim V := by
  rw [← ringKrullDim_eq_of_surjective_of_ker_le_nilradical
    (piS V.toSubring V.nonunits.toAddSubgroup (nonunits_smul_mem V) (p := 2))
    (piS_surjective (S := V.toSubring) (M := V.nonunits.toAddSubgroup) (hM := nonunits_smul_mem V)) (fun r hr => ⟨2, by rw [pow_two]; exact mul_self_eq_zero_of_mem_P hr⟩)]
  exact (ringKrullDim_eq_of_ringEquiv (subringEquiv V)).symm

theorem height_QV (prm : R_146.Param) : ((QV prm).height : WithBot ℕ∞) = ringKrullDim prm.V₁ := by
  let := (toTV prm).toAlgebra
  have := isLocalization_QV prm
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height (QV prm) (TV (p := 2) prm.V₁),
    ringKrullDim_TV]

theorem height_QW (prm : R_146.Param) : ((QW prm).height : WithBot ℕ∞) = ringKrullDim prm.V₂ := by
  let := (toV₂ prm).toAlgebra
  have := isLocalization_QW prm
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height (QW prm) prm.V₂.toSubring]
  exact (ringKrullDim_eq_of_ringEquiv (subringEquiv prm.V₂)).symm

end R_146

open R_146 R_146 in
/-- **`DIM_000001` for `RING_000146`: `dim R = max(dim V₁, dim V₂)`.**  `R` has exactly the two
maximal ideals `Q_V`, `Q_W`, with localizations `T_{V₁}` (which has square-zero kernel onto `V₁`) and
`V₂`; the Krull dimension is the larger of the two heights.  The ranks of `V₁`, `V₂` are free in
DaRT's family (any pair of independent maximal valuation rings of `F`), so there is no single
number. -/
@[dart_ring_fact]
theorem R_146_krullDim_eq (prm : R_146.Param) :
    ringClassicalKrullDim (R_146 prm) = ringKrullDim prm.V₁ ⊔ ringKrullDim prm.V₂ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (TR prm) = _
  refine le_antisymm ((ringKrullDim_le_iff_isMaximal_height_le _).2 fun m hm => ?_)
    (sup_le ?_ ?_)
  · rcases isMaximal_eq_QV_or_QW prm m hm with rfl | rfl
    · rw [height_QV]; exact le_sup_left
    · rw [height_QW]; exact le_sup_right
  · rw [← height_QV]; exact Ideal.height_le_ringKrullDim_of_isPrime
  · rw [← height_QW]; exact Ideal.height_le_ringKrullDim_of_isPrime

@[dart_ring_fact]
theorem R_146_krullDim_op_eq (prm : R_146.Param) :
    ringClassicalKrullDim (R_146 prm)ᵐᵒᵖ = ringKrullDim prm.V₁ ⊔ ringKrullDim prm.V₂ := by
  rw [ringClassicalKrullDim_op]
  exact R_146_krullDim_eq prm

end DartLean
