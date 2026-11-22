module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.Rings.R_221.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000225`: `RING_000221` (periodic integer sequences) `SUBRING_OF`
`RING_000177` (`∏_ℕ ℚ`), via the inclusion into `∏_ℕ ℤ` followed by the coordinatewise cast. -/
@[dart_ring_rel]
theorem RR_225 : SubringOf R_221 R_177 :=
  ⟨(RingHom.pi fun k : ℕ ↦ (Int.castRingHom ℚ).comp
      ((Pi.evalRingHom (fun _ : ℕ => ℤ) k).comp R_221.subring.subtype)), fun a b h ↦
    Subtype.ext <| funext fun k ↦ by
      have := congrFun h k
      change ((a.val k : ℤ) : ℚ) = ((b.val k : ℤ) : ℚ) at this
      exact_mod_cast this⟩

end DartLean
