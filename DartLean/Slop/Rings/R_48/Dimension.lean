module

public import DartLean.Slop.Rings.R_48.Def
public import DartLean.Slop.Polynomial.RatFuncCountable

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `ℵ₀` for `RING_000048`.**  `F_p(x)` is countable
(`countable_ratFunc`, `ZMod p` being finite) and infinite: `Polynomial (ZMod p)` is infinite
(`X^n` are pairwise distinct by degree) and embeds into `RatFunc (ZMod p)` via the (injective)
fraction map. -/
@[dart_ring_fact]
theorem R_48_card_eq (prm : R_48.Param) : Cardinal.mk (R_48 prm) = Cardinal.aleph0 := by
  have hc : Countable (R_48 prm) := by
    change Countable (RatFunc (ZMod prm.p)); exact countable_ratFunc
  have hi : Infinite (R_48 prm) := by
    change Infinite (RatFunc (ZMod prm.p))
    have hinjP : Function.Injective
        (algebraMap (Polynomial (ZMod prm.p)) (RatFunc (ZMod prm.p))) :=
      IsFractionRing.injective _ _
    have hinfP : Infinite (Polynomial (ZMod prm.p)) :=
      Infinite.of_injective (fun n : ℕ => Polynomial.X ^ n) (fun a b h => by
        simpa using congrArg Polynomial.natDegree h)
    exact Infinite.of_injective _ hinjP
  exact Cardinal.mk_eq_aleph0 _

end DartLean
