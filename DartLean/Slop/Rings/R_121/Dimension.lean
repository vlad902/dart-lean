module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_121.Def
public import DartLean.Slop.Rings.R_121.Udim
public import DartLean.Slop.ChainConditions.UdimRingEquiv
public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

open Cardinal

namespace DartLean

namespace R_121

/-- `k` is infinite: `λ` is a unit of infinite order. -/
theorem infinite_k (prm : R_121.Param.{u}) : Infinite prm.k := by
  by_contra h
  have : Finite prm.k := not_infinite_iff_finite.mp h
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite (lamUnit prm)).exists_pow_eq_one
  exact prm.lam_not_root_of_unity n hn (by simpa using congrArg Units.val hpow)

/-- The scalars `k ↪ R_121`. -/
noncomputable def kToR (prm : R_121.Param.{u}) : prm.k →+* R_121 prm :=
  (SkewGroup.constHom : R_121.S prm →+* SkewMonoidAlgebra (R_121.S prm)
    (Multiplicative (ZMod 2))).comp (Sconst prm)

end R_121

/-- **`RING_000121` has cardinality `#k`** (`DIM_000003`).  As a set `R_121` is
`(ℤ/2 →₀ (ℤ →₀ (ℤ →₀ k)))`, of cardinality `max ℵ₀ #k`, and `k` is infinite because `λ` is not a
root of unity. -/
@[dart_ring_fact]
theorem R_121_card_eq (prm : R_121.Param.{u}) : Cardinal.mk (R_121 prm) = #prm.k := by
  have hk := R_121.infinite_k prm
  have : Infinite (R_121 prm) := Infinite.of_injective _ (R_121.kToR prm).injective
  have : Countable (Multiplicative (ZMod 2)) := inferInstanceAs (Countable (ZMod 2))
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  rw [← max_eq_right (aleph0_le_mk prm.k)]
  refine CardFam.mk_eq_max_of_le (R_121.kToR prm) ?_
  change #(SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2))) ≤ _
  rw [SkewMonoidAlgebra.coeffAddEquiv.toEquiv.cardinal_eq]
  refine (CardFam.mk_finsupp_countable_le _ _).trans (max_le (le_max_left _ _) ?_)
  rw [SkewMonoidAlgebra.coeffAddEquiv.toEquiv.cardinal_eq, CardFam.mk_finsupp_countable]
  refine max_le (le_max_left _ _) ?_
  change #(MonoidAlgebra prm.k (Multiplicative ℤ)) ≤ _
  rw [MonoidAlgebra.cardinalMk_eq_max_lift_of_infinite, mk_eq_aleph0 (Multiplicative ℤ),
    lift_aleph0, lift_uzero, max_comm]

/-- **`w.gl.dim R_121 = ∞`** (`DIM_000005`).  Goodearl (LNM 734, p. 129) records that the
Zalesskii–Neroslavskii ring of Example II has infinite global dimension (after Stafford).  Here:
`ε = 1 + h` is square-zero with left annihilator `R ε`, so `R ⧸ R ε` has a periodic free resolution,
and it is not flat because `ε ∉ ε R ε` (`GlobalDimNonReduced.weakGlobalDim_eq_top_of_mul_self_eq_zero`). -/
@[dart_ring_fact]
theorem R_121_weakGlobalDim_eq (prm : R_121.Param.{u}) : weakGlobalDim (R_121 prm) = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_mul_self_eq_zero (R := R_121.SA prm)
    (R_121.eps_mul_eps prm) (R_121.ann_eps prm) (R_121.eps_not_mem prm)

/-- **`l.gl.dim R_121 = ∞`** (`DIM_000004`, left). -/
@[dart_ring_fact]
theorem R_121_globalDimension_eq (prm : R_121.Param.{u}) :
    globalDimension.{u} (R_121 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_121_weakGlobalDim_eq prm)

/-- **`r.gl.dim R_121 = ∞`** (`DIM_000004`, right): Auslander's `l.gl.dim = r.gl.dim` for the
two-sided Noetherian ring `R_121`. -/
@[dart_ring_fact]
theorem R_121_globalDimension_op_eq (prm : R_121.Param.{u}) :
    globalDimension.{u} (R_121 prm)ᵐᵒᵖ = ⊤ := by
  have : IsNoetherianRing (R_121 prm) := P_64_left_R_121 prm
  have : IsNoetherianRing (R_121 prm)ᵐᵒᵖ := P_64_right_R_121 prm
  rw [← globalDimension_eq_globalDimension_op, R_121_globalDimension_eq]

/-- **`udim R_121 = 2` on the left** (`DIM_000006`).  `R = S ⊕ S h` is free of rank `2` over the
Ore domain `S`, so `udim ≤ 2`; `R ε ∩ R ε y = 0` with `ε = 1 + h` gives `udim ≥ 2`
(`R_121.udim_eq_two`). -/
@[dart_ring_fact]
theorem R_121_udim_eq (prm : R_121.Param.{u}) : udim (R_121 prm) (R_121 prm) = 2 :=
  R_121.udim_eq_two prm

/-- **`udim R_121 = 2` on the right** (`DIM_000006`), via the involution `R_121 ≃ R_121ᵒᵖ`. -/
@[dart_ring_fact]
theorem R_121_udim_op_eq (prm : R_121.Param.{u}) :
    udim (R_121 prm)ᵐᵒᵖ (R_121 prm)ᵐᵒᵖ = 2 := by
  obtain ⟨inst⟩ := P_163_R_121 prm
  rw [← udim_ringEquiv (starRingEquiv : R_121 prm ≃+* (R_121 prm)ᵐᵒᵖ)]
  exact R_121.udim_eq_two prm

end DartLean
