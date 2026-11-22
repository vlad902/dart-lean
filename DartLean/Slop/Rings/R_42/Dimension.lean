module

public import DartLean.Slop.Rings.R_42.Def
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `𝔠` for `RING_000042`.**  `R_42 prm = R_42.Lam prm.k` is, on the
nose, `PowerSeries prm.k × R_42.Tail prm.k`, and `R_42.Tail prm.k` is a type synonym for
`PowerSeries prm.k`; `prm.k` is countably infinite (`Param`), so `#(PowerSeries prm.k) = 𝔠`
(`powerSeries_card_eq_continuum`) and `𝔠 · 𝔠 = 𝔠`. -/
@[dart_ring_fact]
theorem R_42_card_eq (prm : R_42.Param.{u}) : Cardinal.mk (R_42 prm) = Cardinal.continuum := by
  have h : Cardinal.mk (R_42 prm) =
      Cardinal.mk (PowerSeries prm.k) * Cardinal.mk (PowerSeries prm.k) := by
    rw [show (R_42 prm : Type u) = (PowerSeries prm.k × R_42.Tail prm.k) from rfl,
      Cardinal.mk_prod]
    simp [R_42.Tail]
  rw [h, powerSeries_card_eq_continuum]
  exact Cardinal.mul_eq_self Cardinal.aleph0_le_continuum

/-- **DART's `DIM_000001` for `RING_000042`: `1`.**  Lam's `k[[x]] ⊕ k[[x]]·y` is the trivial
extension `k[[x]] ⋉ k[[x]]y`, so it has the classical Krull dimension of the DVR `k[[x]]`. -/
@[dart_ring_fact]
theorem R_42_krullDim_eq (prm : R_42.Param.{u}) :
    ringClassicalKrullDim (R_42 prm) = 1 := by
  change ringClassicalKrullDim (TrivSqZeroExt (PowerSeries prm.k) (R_42.Tail prm.k)) = 1
  rw [ringClassicalKrullDim_trivSqZeroExt, ringClassicalKrullDim_eq_ringKrullDim,
    IsDiscreteValuationRing.ringKrullDim_eq_one]

namespace R_42

variable {k : Type u} [Field k]

/-- The `y`-coefficient `M = k[[x]]·y → k[[x]]`, left `k[[x]]`-linear. -/
noncomputable def tailVal : Tail k →ₗ[PowerSeries k] PowerSeries k where
  toFun m := m.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Left loop**: `k[[x]]` is a left direct summand of `M = k[[x]]·y`. -/
theorem weakGlobalDim_lam_eq_top : weakGlobalDim (Lam k) = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_tsze_eq_top (tailVal (k := k)) (m := Tail.mk 1) rfl

open MulOpposite in
/-- **Right loop**: `y R = k y ≅ R ⧸ J` is a right direct summand of `J` (via the constant term of
the `y`-coefficient), and `y ∉ J y`. -/
theorem weakGlobalDim_lam_op_eq_top : weakGlobalDim (Lam k)ᵐᵒᵖ = ⊤ := by
  let χ₀ : Lam k →+* k := PowerSeries.constantCoeff.comp GlobalDimNonReduced.tszeFst
  let χ : (Lam k)ᵐᵒᵖ →+* k := χ₀.fromOpposite fun _ _ => Commute.all _ _
  have hχ : ∀ a, χ a = PowerSeries.constantCoeff (unop a).fst := fun _ => rfl
  refine GlobalDimNonReduced.weakGlobalDim_eq_top_of_loop_char' χ
    (fun c => ⟨op (pair (PowerSeries.C c) 0), by simp [hχ]⟩) (v := op (yElt k))
    (by simp [hχ, yElt]) (fun a ha => ?_) (fun a ha h => ?_)
    ⟨⟨fun x => PowerSeries.constantCoeff (unop x.val).snd.val,
      map_zero (PowerSeries.constantCoeff (R := k))⟩,
      fun x y => map_add (PowerSeries.constantCoeff (R := k)) (unop x.val).snd.val
        (unop y.val).snd.val⟩ (fun r x => ?_) ?_
  · rw [hχ] at ha
    change op (yElt k * unop a) = 0
    rw [← pair_fst_snd (unop a), yElt, pair_mul]
    simp [ha]
  · rw [hχ] at ha
    have h' : unop a * yElt k = yElt k := congrArg unop h
    rw [← pair_fst_snd (unop a), yElt, pair_mul, pair_inj] at h'
    have := congrArg PowerSeries.constantCoeff h'.2
    simp [ha] at this
  · obtain ⟨x, hx⟩ := x
    have hx' : PowerSeries.constantCoeff (unop x).fst = 0 := hx
    change PowerSeries.constantCoeff (unop x * unop r).snd.val =
      PowerSeries.constantCoeff (unop r).fst * PowerSeries.constantCoeff (unop x).snd.val
    rw [← pair_fst_snd (unop x), ← pair_fst_snd (unop r), pair_mul, snd_val_pair]
    simp [hx', mul_comm]
  · change PowerSeries.constantCoeff (yElt k).snd.val = 1
    simp [yElt]

end R_42

/-- **`DIM_000005` for `RING_000042`: weak global dimension `∞`.**  `R = k[[x]] ⋉ k[[x]]y`, and
`k[[x]]` is a left direct summand of `k[[x]]y`, so `(0, y)` is a loop at the square-zero ideal
`k[[x]]y` (`GlobalDimNonReduced.weakGlobalDim_tsze_eq_top`). -/
@[dart_ring_fact]
theorem R_42_weakGlobalDim_eq (prm : R_42.Param.{u}) : weakGlobalDim (R_42 prm) = ⊤ :=
  R_42.weakGlobalDim_lam_eq_top

/-- **`DIM_000004` (left) for `RING_000042`: global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_42_globalDimension_eq (prm : R_42.Param.{u}) :
    globalDimension.{u} (R_42 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_42_weakGlobalDim_eq prm)

/-- **`DIM_000004` (right) for `RING_000042`: global dimension `∞`.**  On the right `y R = k y`
is the simple module, split off `J` by the constant term of the `y`-coefficient, and it is not
flat since `y ∉ J y` (`R_42.weakGlobalDim_lam_op_eq_top`). -/
@[dart_ring_fact]
theorem R_42_globalDimension_op_eq (prm : R_42.Param.{u}) :
    globalDimension.{u} (R_42 prm)ᵐᵒᵖ = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top
    (R_42.weakGlobalDim_lam_op_eq_top (k := prm.k))

section
/-- **DART's `DIM_000006` for `RING_000042`**, left: uniform dimension `2`, for every countably
infinite field `k`. -/
@[dart_ring_fact]
theorem R_42_udim_eq (prm : R_42.Param.{u}) : udim (R_42 prm) (R_42 prm) = 2 :=
  UDC.udim_pair_eq_two (T := R_42.Lam prm.k) R_42.pair (R_42.eps prm.k)
    (fun z => ⟨z.fst, z.snd.val, (R_42.pair_fst_snd z).symm⟩) (fun h => R_42.pair_inj.mp h)
    R_42.pair_add (fun a b c d => by rw [R_42.pair_mul, mul_comm b]) R_42.pair_zero
    PowerSeries.X_ne_zero (by simp)
end

end DartLean
