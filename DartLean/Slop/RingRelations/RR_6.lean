module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_64.Def
public import DartLean.Slop.Rings.R_27.Def

@[expose] public section

namespace DartLean

namespace RR_6

/-- `ℚ[[x², x³]] ↪ ℚ⟦x⟧ ↪ ℝ⟦x⟧`. -/
noncomputable def emb : R_64 →+* PowerSeries ℝ :=
  (PowerSeries.map (Rat.castHom ℝ)).comp (algebraMap R_64 (PowerSeries ℚ))

theorem emb_injective : Function.Injective emb :=
  (PowerSeries.map_injective (Rat.castHom ℝ) Rat.cast_injective).comp
    R_64_algebraMap_injective

end RR_6

/-- `RINGRELATION_000006`: `RING_000064` (`ℚ[[x², x³]]`) `SUBRING_OF` `RING_000027` (`ℝ⟦x⟧`).
The map is the inclusion `ℚ[[x², x³]] ↪ ℚ⟦x⟧` followed by the coefficientwise embedding
`ℚ⟦x⟧ ↪ ℝ⟦x⟧`. -/
@[dart_ring_rel]
theorem RR_6 : SubringOf R_64 R_27 :=
  ⟨RR_6.emb, RR_6.emb_injective⟩

end DartLean
