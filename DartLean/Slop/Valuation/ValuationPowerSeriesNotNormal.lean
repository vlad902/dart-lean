module

public import DartLean.Slop.Rings.R_100099.Def
public import DartLean.Slop.RingTheorems.T_295
public import DartLean.RingProperties.P_127.Def

@[expose] public section

/-! # A GCD (valuation) domain whose power series ring is not integrally closed

`R_100099.V` (the rank-`ω` Hahn-series valuation domain of `ColexHahnValuationRing.lean`) is a
valuation domain, hence Bézout, hence a GCD domain (`P_123`, via `T_295`).  But `V⟦X⟧` is not
integrally closed (`R_100099.not_isIntegrallyClosed`, the constructive form of Ohm's
Theorem 0.1, *Some counterexamples related to integral closure in `D[[x]]`*, Trans. Amer. Math.
Soc. 122 (1966) 321–333).  So this single witness refutes `MP_14` for every property sandwiched
between "GCD domain" (`P_123`) and "integrally closed domain" (`P_127`): `P_123`, `P_126`, `P_127`,
and (for domains) `P_118`. -/

noncomputable section

namespace DartLean
namespace ValuationPowerSeriesNotNormal

universe u

open PowerSeries

/-- The rank-`ω` Hahn-series valuation domain is a GCD domain. -/
theorem P_123_colexHahnV : P_123.left (R_100099.V.{u}) :=
  T_295 ⟨Or.inl ⟨inferInstance, inferInstance⟩, ⟨⟨mul_comm⟩⟩⟩

/-- `V⟦X⟧` is not an integrally closed domain. -/
theorem not_P_127_powerSeries_colexHahnV : ¬ P_127.left (PowerSeries R_100099.V.{u}) := by
  rintro ⟨_, _, hic⟩
  exact R_100099.not_isIntegrallyClosed.{u} hic

end ValuationPowerSeriesNotNormal
end DartLean
