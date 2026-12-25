module

public import DartLean.Slop.Rings.R_227.Properties
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

namespace DartLean

/-- The constant sequences embed `ℚ` in `R_227`. -/
instance R_227_infinite : Infinite R_227 :=
  Infinite.of_injective (fun q : ℚ => (⟨fun _ => q, 1, one_pos, fun _ => rfl⟩ : R_227))
    fun _ _ h => congrFun (congrArg Subtype.val h) 0

/-- `RING_000227` has cardinality `ℵ₀`. -/
@[dart_ring_fact]
theorem R_227_card_eq : Cardinal.mk R_227 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _

end DartLean
