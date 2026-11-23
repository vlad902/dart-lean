module

public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Rings.R_182.Subsets
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.RingTheory.Henselian.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_100` -/

namespace DartLean

section

universe u

/-! ### Power series rings (`MP_14`) — **REFUTED** -/

end

section

universe u

/-- **`MP_11` ("is local") is FALSE for `P_100`.**  DART-unrecorded.  DART's `R_182 = lim ℚ^{2ⁿ}` is a
commutative von Neumann regular ring, so every stalk is a field
(`isField_localizationAtPrime_of_isVonNeumannRegular`), whose socle is everything; but its
idempotents form an atomless Boolean algebra and its socle is `0` (`R_182_socle_eq`). -/
@[dart_metaproperty]
theorem not_MP_11_P_100 : ¬ MP_11.{u} P_100 :=
  not_MP_11_of_vonNeumannRegular_witness (B := ULift.{u} R_182)
    (R_182_isVonNeumannRegular.of_ringEquiv ULift.ringEquiv.symm)
    (fun {K} _ hK => by
      let := hK.toField
      change Ring.socle K ≠ ⊥
      rw [(socle_eq_top_iff_isSemisimpleRing K).2 inferInstance]
      exact top_ne_bot)
    (fun h => h (by
      rw [← socle_map (ULift.ringEquiv.symm : R_182 ≃+* ULift.{u} R_182), R_182_socle_eq,
        Ideal.map_bot]))

end

end DartLean
