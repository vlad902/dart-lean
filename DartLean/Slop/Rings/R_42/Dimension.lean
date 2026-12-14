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

end R_42

/-- **`DIM_000005` for `RING_000042`: weak global dimension `∞`.**  `R = k[[x]] ⋉ k[[x]]y`, and
`k[[x]]` is a left direct summand of `k[[x]]y`, so `(0, y)` is a loop at the square-zero ideal
`k[[x]]y` (`GlobalDimNonReduced.weakGlobalDim_tsze_eq_top`). -/
@[dart_ring_fact]
theorem R_42_weakGlobalDim_eq (prm : R_42.Param.{u}) : weakGlobalDim (R_42 prm) = ⊤ :=
  R_42.weakGlobalDim_lam_eq_top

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
