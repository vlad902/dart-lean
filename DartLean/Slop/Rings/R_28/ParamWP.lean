module

public import DartLean.Slop.RingTheorems.T_100076
public import DartLean.Slop.Framework.StarChirality
public import DartLean.Slop.Rings.R_133.Properties
public import DartLean.Slop.OreExtension.DifferentialPolynomialCommField
public import DartLean.Slop.Rings.R_28.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

universe u

/-! # The member WP: `R_133` over `ℚ(t)` with coefficientwise `d/dt` -/

/-- The `R_133` parameters `X = ℕ`, `K = ℚ(t)`. -/
noncomputable def R_28.prmWP : R_133.Param.{u} where
  X := ULift.{u} ℕ
  K := R_28.Wit.{u}

/-- The variable `t` of `ℚ(t)`. -/
noncomputable def R_28.tWP : R_28.prmWP.{u}.K := ULift.up RatFunc.X

/-- The coefficientwise `d/dt` on `R_133 prmWP`. -/
noncomputable def R_28.derivWP : RingDerivation (R_133 R_28.prmWP.{u}) :=
  R_133.coeffDeriv (prm := R_28.prmWP.{u}) R_28.witDeriv.{u}

theorem R_28.derivWP_t :
    R_28.derivWP.{u} (algebraMap R_28.prmWP.{u}.K (R_133 R_28.prmWP.{u})
      R_28.tWP.{u}) = 1 := by
  have h1 := R_133.coeffDeriv_algebraMap (prm := R_28.prmWP.{u}) R_28.witDeriv.{u}
    R_28.tWP.{u}
  have h2 : R_28.witDeriv.{u} (ULift.up RatFunc.X) = 1 := R_28.witDeriv_X
  refine h1.trans ?_
  erw [h2]
  exact map_one _

/-- **WP**: `k = R_133 (ℕ, ℚ(t))` with the derivation extending `d/dt` on `ℚ(t)`. -/
noncomputable def R_28.paramWP : R_28.Param.{u} where
  k := R_133 R_28.prmWP.{u}
  simple := P_3_R_133 _
  charZero :=
    haveI : CharZero R_28.prmWP.{u}.K := inferInstanceAs (CharZero R_28.Wit.{u})
    (RingHom.charZero_iff (algebraMap R_28.prmWP.{u}.K (R_133 R_28.prmWP.{u})).injective).mp this
  d := R_28.derivWP
  not_inner := by
    rintro ⟨c, hc⟩
    have h := hc (algebraMap R_28.prmWP.{u}.K (R_133 R_28.prmWP.{u})
      R_28.tWP.{u})
    rw [R_28.derivWP_t.{u}] at h
    rw [← Algebra.commutes (R := R_28.prmWP.{u}.K) R_28.tWP.{u} c, sub_self] at h
    exact one_ne_zero h

/-- **WP is not Dedekind finite** (`PROP_000041`): `k = R_133` is not, and `k ↪ k[x; d]`. -/
theorem not_P_41_R_28_paramWP : ¬ P_41 (R_28 R_28.paramWP.{u}) := by
  intro h
  have hdf : IsDedekindFiniteMonoid (R_28 R_28.paramWP.{u}) := h
  apply not_P_41_R_133 R_28.prmWP.{u}
  have key : ∀ a b : R_28.paramWP.{u}.k, a * b = 1 → b * a = 1 := fun a b hab => by
    have h1 : R_28.C R_28.paramWP.{u} a * R_28.C R_28.paramWP.{u} b = 1 := by
      rw [← map_mul, hab, map_one]
    have h2 := hdf.mul_eq_one_symm h1
    apply R_28.C_injective R_28.paramWP.{u}
    rw [map_mul, h2, map_one]
  exact ⟨fun {a b} hab => key a b hab⟩

/-- **WP is involutive** (`PROP_000163`): `x ↔ x*` on `R_133`, `y ↦ −y`. -/
theorem P_163_R_28_paramWP : P_163 (R_28 R_28.paramWP.{u}) :=
  DiffPoly.P_163_of_anti (k := R_28.paramWP.{u}.k) R_28.paramWP.{u}.d
    (R_133.sigma (prm := R_28.prmWP.{u})).toRingHom
    (RingHom.ext fun r => R_133.sigma_sigma r)
    (fun a => R_133.sigma_coeffDeriv (prm := R_28.prmWP.{u}) R_28.witDeriv.{u} a)

theorem not_P_110_left_R_28_paramWP : ¬ P_110.left (R_28 R_28.paramWP.{u}) := fun h => by
  obtain ⟨st⟩ := P_163_R_28_paramWP.{u}
  exact not_P_41_R_28_paramWP (T_100076 ⟨h, RingProperty.right_of_starRing st h⟩)

theorem not_P_110_right_R_28_paramWP : ¬ P_110.right (R_28 R_28.paramWP.{u}) := fun h => by
  obtain ⟨st⟩ := P_163_R_28_paramWP.{u}
  exact not_P_41_R_28_paramWP
    (T_100076 ⟨(RingProperty.left_iff_right_of_starRing st).mpr h, h⟩)

end DartLean
