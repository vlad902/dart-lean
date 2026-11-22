module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_31.Properties
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Rings.R_31.SingularIdeal
public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric
public import DartLean.Slop.Rings.R_31.Basis

@[expose] public section

/-! # Global and weak global dimension of `RING_000031`

Bergman's ring `R = KS/cKS` (Chatters–Hajarnavis, *Rings with Chain Conditions*, Example 1.36)
has **infinite** weak global dimension, hence infinite left and right global dimension.

The half-translation `t(x) = x + 1/2` gives the square-zero basis element `u = basisElem t`
(Chatters–Hajarnavis, p. 29), and its left annihilator is exactly `R u`: a basis element `s ∈ T`
has `s t ∉ T` iff `qP s ≤ valP t = p + 1/2`, iff `nP s ≤ nP t = p - 1/2`, iff `s ∈ R t`
(`basisElem_eq_mul_right`); and the `s` with `s t ∈ T` cannot occur in a left annihilator,
since right multiplication by `t` is injective on `T`.  So `0 → R u → R → R u → 0` is exact and
`R u` is not flat (`u ∉ u R u`, because `R` is uniform and so has no idempotents other than
`0, 1`), which is `GlobalDimNonReduced.weakGlobalDim_eq_top_of_mul_self_eq_zero`. -/

namespace DartLean

section

universe u

namespace R_31

variable {prm : Param.{u}}

/-- `t⁻¹(p) = p - 1/2`. -/
theorem nP_t : nP (t prm) = prm.p - 1 / 2 := by
  have h := apply_nP (t prm)
  rw [coe_t, half_apply] at h
  linarith

/-- `nP s = qP s - 1`: `s⁻¹` commutes with the unit translation. -/
theorem nP_eq_qP_sub_one (s : S prm) : nP s = qP s - 1 := by
  have h := AnalyticTrans.map_add_one ((s : AnalyticTrans)⁻¹) prm.p
  change qP s = nP s + 1 at h
  linarith

/-- **The left annihilator of `u = basisElem t` is `R u`.** -/
theorem exists_eq_mul_basisElem_t_of_mul_eq_zero {z : R_31 prm}
    (hz : z * basisElem prm (t prm) = 0) : ∃ v : R_31 prm, z = v * basisElem prm (t prm) := by
  classical
  set f := rep prm z
  have hfz : mk prm f = z := mk_rep prm z
  -- the products in `KS`
  have hmk : mk prm (f * MonoidAlgebra.single (t prm) 1) = 0 := by
    rw [map_mul, hfz]; exact hz
  -- every support element `s` has `s * t ∉ T`
  have hbad : ∀ s ∈ f.coeff.support, s * t prm ∉ T prm := by
    intro s hs hsT
    have h0 := (mk_eq_zero_iff _).1 hmk (s * t prm) hsT
    have hcoeff : (f * MonoidAlgebra.single (t prm) 1).coeff (s * t prm) = f.coeff s * 1 :=
      MonoidAlgebra.coeff_mul_single_eq_coeff_mul s
        (fun _ _ => ⟨mul_right_cancel', fun h => h ▸ rfl⟩)
    rw [hcoeff, mul_one] at h0
    exact (Finsupp.mem_support_iff.1 hs) h0
  have hrep : f = ∑ s ∈ f.coeff.support, MonoidAlgebra.single s (f.coeff s) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
    simp [Finsupp.sum]
  -- each term lies in `R u`
  have hterm : ∀ s ∈ f.coeff.support,
      ∃ v : R_31 prm, mk prm (MonoidAlgebra.single s (f.coeff s)) = v * basisElem prm (t prm) := by
    intro s hs
    have hq : qP s ≤ valP (t prm) := not_lt.1 fun h => hbad s hs ((mul_mem_T_iff _ _).2 h)
    have hvt : valP (t prm) = prm.p + 1 / 2 := by
      change half prm.p = _; rw [half_apply]
    have hn : nP s ≤ nP (t prm) := by
      rw [nP_eq_qP_sub_one, nP_t]; linarith
    obtain ⟨r, hr⟩ := basisElem_eq_mul_right hn
    exact ⟨algebraMap prm.K (R_31 prm) (f.coeff s) * r, by rw [mk_single, hr, mul_assoc]⟩
  choose! v hv using hterm
  refine ⟨∑ s ∈ f.coeff.support, v s, ?_⟩
  rw [← hfz, Finset.sum_mul]
  conv_lhs => rw [hrep]
  rw [map_sum]
  exact Finset.sum_congr rfl hv

/-- `R_31` has no idempotents other than `0` and `1`: it is left uniform. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem {e : R_31 prm} (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  by_contra hne
  rw [not_or] at hne
  have h1 : (Submodule.span (R_31 prm) {e}) ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]; exact hne.1
  have h2 : (Submodule.span (R_31 prm) {1 - e}) ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot, sub_eq_zero]
    exact fun h => hne.2 h.symm
  refine inf_ne_bot_left prm _ _ h1 h2 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2
  have hb' : b • (1 - e) * e = a • e * e := by rw [hb]
  simp only [smul_eq_mul, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero] at hb'
  simpa using hb'.symm

end R_31

end

open Cardinal

/-- A ring without ACC on principal left ideals is infinite: a finite ring has finitely many
ideals. -/
theorem CardFam.infinite_of_not_P_88_left {R : Type u} [Ring R] (h : ¬ P_88.left R) : Infinite R :=
  not_finite_iff_infinite.mp fun _ => h <| by
    have : Finite (Ideal R) := Finite.of_injective _ SetLike.coe_injective
    exact Finite.to_wellFoundedGT

/-- **`RING_000031` has cardinality `max ℵ₀ #K`** (`DIM_000003`).  `R_31 = KS/cKS` with `S`
inside Bergman's countable group `G`, so `#R_31 ≤ #KS ≤ max ℵ₀ #K`; conversely `K` embeds, and
`R_31` is infinite since it fails ACC on principal left ideals (`not_P_88_left_R_31`). -/
@[dart_ring_fact]
theorem R_31_card_eq (prm : R_31.Param.{u}) : Cardinal.mk (R_31 prm) = max ℵ₀ (#prm.K) := by
  have : Infinite (R_31 prm) := CardFam.infinite_of_not_P_88_left (not_P_88_left_R_31 prm)
  have hS : Countable (R_31.S prm) :=
    (bergmanG_countable.mono fun _ hg => R_31.mem_bergmanG_of_mem_S hg).to_subtype
  refine CardFam.mk_eq_max_of_le ((Ideal.Quotient.mk (R_31.cKS prm)).comp
    (algebraMap prm.K (R_31.KS prm))) ?_
  refine (mk_le_of_surjective Ideal.Quotient.mk_surjective).trans ?_
  rw [MonoidAlgebra.coeffEquiv.cardinal_eq]
  exact CardFam.mk_finsupp_countable_le _ _

/-- **`RING_000031` has classical Krull dimension `1`** (`DIM_000001`).  The two-sided ideals are
exactly `0 ⊊ U = ker aug ⊊ R` (`R_31.twoSidedIdeal_trichotomy`, Chatters–Hajarnavis, *Rings with
Chain Conditions*, Example 1.36, p. 29) and `R` is fully prime (`P_17_R_31`), so the primes are
the chain `0 ⊊ U`. -/
@[dart_ring_fact]
theorem R_31_krullDim_eq (prm : R_31.Param.{u}) :
    ringClassicalKrullDim (R_31 prm) = 1 := by
  refine ringClassicalKrullDim_eq_one_of_P_17 (P_17_R_31 prm)
    (TwoSidedIdeal.ker (R_31.aug prm : R_31 prm →+* prm.K)) R_31.ker_aug_ne_bot ?_
    fun I h0 ht => (R_31.twoSidedIdeal_trichotomy I).resolve_left h0 |>.resolve_right ht
  intro h
  have h1 : (1 : R_31 prm) ∈ TwoSidedIdeal.ker (R_31.aug prm : R_31 prm →+* prm.K) :=
    h ▸ TwoSidedIdeal.mem_top _
  rw [TwoSidedIdeal.mem_ker, map_one] at h1
  exact one_ne_zero h1

section
open R_31 in
/-- **`DIM_000005` for `RING_000031`: weak global dimension `∞`.**  `u = basisElem t`
(`t(x) = x + 1/2`) is square-zero with left annihilator `R u`, so `R u ≅ R ⧸ R u` is its own
syzygy, and it is not flat since `u ∉ u R u` (`R` has no nontrivial idempotents). -/
@[dart_ring_fact]
theorem R_31_weakGlobalDim_eq (prm : R_31.Param.{u}) : weakGlobalDim (R_31 prm) = ⊤ := by
  refine GlobalDimNonReduced.weakGlobalDim_eq_top_of_mul_self_eq_zero (basisElem_t_mul_self prm)
    (fun z hz => exists_eq_mul_basisElem_t_of_mul_eq_zero hz) fun w hw => ?_
  have hidem : IsIdempotentElem (w * basisElem prm (t prm)) := by
    rw [IsIdempotentElem, mul_assoc w, hw]
  rcases eq_zero_or_eq_one_of_isIdempotentElem hidem with h | h
  · rw [h, mul_zero] at hw
    exact basisElem_ne_zero_of_mem_T t_mem_T hw.symm
  · have := congrArg (aug prm) h
    rw [map_mul, aug_basisElem_t, mul_zero, map_one] at this
    exact zero_ne_one this
end

section
/-- **`DIM_000004` (left) for `RING_000031`: global dimension `∞`** (`w.gl.dim ≤ gl.dim`). -/
@[dart_ring_fact]
theorem R_31_globalDimension_eq (prm : R_31.Param.{u}) : globalDimension.{u} (R_31 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_31_weakGlobalDim_eq prm)
end

section
/-- **`DIM_000004` (right) for `RING_000031`: global dimension `∞`** (`w.gl.dim ≤ r.gl.dim`). -/
@[dart_ring_fact]
theorem R_31_globalDimension_op_eq (prm : R_31.Param.{u}) :
    globalDimension.{u} (R_31 prm)ᵐᵒᵖ = ⊤ :=
  top_le_iff.mp ((R_31_weakGlobalDim_eq prm).symm.le.trans
    (weakGlobalDim_le_globalDimension_op (R_31 prm)))
end

end DartLean
