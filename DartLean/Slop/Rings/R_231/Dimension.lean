module

public import DartLean.Slop.Rings.R_231.Properties
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

namespace DartLean

instance R_231_countable : Countable R_231 := P_149_R_231

/-- The constant sequences embed `ℚ` in `R_231`. -/
instance R_231_infinite : Infinite R_231 :=
  Infinite.of_injective (fun q : ℚ => (⟨fun _ => q, 1, one_pos, 0, fun _ _ => ⟨rfl, trivial⟩⟩ : R_231))
    fun _ _ h => congrFun (congrArg Subtype.val h) 0

/-- `RING_000231` has cardinality `ℵ₀`. -/
@[dart_ring_fact]
theorem R_231_card_eq : Cardinal.mk R_231 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _

end DartLean
