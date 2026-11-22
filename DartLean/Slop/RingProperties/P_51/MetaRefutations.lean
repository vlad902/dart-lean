module

public import DartLean.Slop.RingProperties.P_51.Meta

@[expose] public section

/-! # Metaproperty refutations for `P_51`

Hand-written `not_MP_<k>_P_51` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

open P51

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_51 : ¬ MP_6.{u} P_51 := fun h =>
  not_P_51_UTProd.{u} (h UpperTri.UTFactor.{u} fun _ => P_51_UT _ _)

end

end DartLean
