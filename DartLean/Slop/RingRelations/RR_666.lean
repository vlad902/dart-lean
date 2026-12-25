module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_221.Def
public import DartLean.Slop.Rings.R_227.Def

@[expose] public section

/-! # Periodic integer sequences are periodic rational sequences -/

namespace DartLean

@[dart_ring_rel]
theorem RR_666 : SubringOf R_221 R_227 :=
  ⟨((Int.castRingHom ℚ).compLeft ℕ |>.comp R_221.subring.subtype).codRestrict (PeriodicSeq ℚ)
    fun a => a.property.imp fun _ h => ⟨h.1, fun i => congrArg (Int.cast : ℤ → ℚ) (h.2 i)⟩,
    fun _ _ h => Subtype.ext <| funext fun i =>
      Int.cast_injective (α := ℚ) (congrFun (congrArg Subtype.val h) i)⟩

end DartLean
