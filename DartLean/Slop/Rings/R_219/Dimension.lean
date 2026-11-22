module

public import DartLean.Slop.Rings.R_219.Def
public import DartLean.Slop.Polynomial.RatFuncCountable

@[expose] public section

namespace DartLean

/-- **`#(𝔽₂(x)) = ℵ₀`.**  `𝔽₂(x)` is countable (`countable_ratFunc`, `ZMod 2` being finite) and
infinite: `Polynomial (ZMod 2)` is infinite (`X^n` are pairwise distinct by degree) and embeds into
`RatFunc (ZMod 2)` via the (injective) fraction map. -/
@[dart_ring_fact]
theorem R_219_card_eq : Cardinal.mk R_219 = Cardinal.aleph0 := by
  have hc : Countable R_219 := by
    change Countable (RatFunc (ZMod 2)); exact countable_ratFunc
  have hi : Infinite R_219 := by
    change Infinite (RatFunc (ZMod 2))
    have hinjP : Function.Injective (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) :=
      IsFractionRing.injective _ _
    have hinfP : Infinite (Polynomial (ZMod 2)) :=
      Infinite.of_injective (fun n : ℕ => Polynomial.X ^ n) (fun a b h => by
        simpa using congrArg Polynomial.natDegree h)
    exact Infinite.of_injective _ hinjP
  exact Cardinal.mk_eq_aleph0 _

end DartLean
