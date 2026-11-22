module

public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Endomorphism.KaplanskyCenter
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Rings.R_182.Subsets
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_101` -/

namespace DartLean

/-- `PROP_000101` does not pass to the centre (`METAPROP_000010`). DART-unrecorded. Witness:
Kaplansky's ring `R = F + A·1 ⊆ End_K(K^(ℕ))` (Lam, GTM 131, (11.21)) with `Z(R) ≅ A`
(`KaplanskyCenter`), `A = ℤ_(2) ⊆ ℚ`: every nonzero left ideal of `R` contains a rank-one idempotent
generating a minimal left ideal, while `soc(ℤ_(2)) = 0`. -/
@[dart_metaproperty]
theorem not_MP_10_P_101.{u} : ¬ MP_10.{u} P_101 :=
  KaplanskyCenter.not_MP_10 KaplanskyCenter.Z2
    (P_101.ulift_iff.mpr (KaplanskyCenter.P_101_left KaplanskyCenter.Z2))
    (fun h => KaplanskyCenter.not_P_101_Z2 (P_101.ulift_iff.mp h))

section

universe u

/-! ### Power series rings (`MP_14`) — **REFUTED** -/

end

section

universe u

/-- **`MP_11` ("is local") is FALSE for `P_101`.**  DART-unrecorded.  DART's `R_182 = lim ℚ^{2ⁿ}` is a
commutative von Neumann regular ring, so every stalk is a field
(`isField_localizationAtPrime_of_isVonNeumannRegular`), whose socle is everything, hence essential;
but its socle is `0` (`R_182_socle_eq`), which is not essential in a nonzero ring. -/
@[dart_metaproperty]
theorem not_MP_11_P_101 : ¬ MP_11.{u} P_101 :=
  not_MP_11_of_vonNeumannRegular_witness (B := ULift.{u} R_182)
    (R_182_isVonNeumannRegular.of_ringEquiv ULift.ringEquiv.symm)
    (fun {K} _ hK => by
      let := hK.toField
      change IsEssential (Ring.socle K)
      rw [(socle_eq_top_iff_isSemisimpleRing K).2 inferInstance]
      exact fun L hL => by rwa [top_inf_eq])
    (not_P_101_of_socle_eq_bot (by
      rw [← socle_map (ULift.ringEquiv.symm : R_182 ≃+* ULift.{u} R_182), R_182_socle_eq,
        Ideal.map_bot]))

end

end DartLean
