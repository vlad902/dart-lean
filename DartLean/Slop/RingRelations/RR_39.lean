module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.QuaternionMap
public import DartLean.Slop.Rings.R_74.Def
public import DartLean.Slop.Rings.R_75.Def

@[expose] public section

namespace DartLean

namespace RR_39

/-- The image of `Quaternion.mapRingHom (Int.castRingHom ℚ)` always has integer coordinates,
hence is Hurwitz. -/
theorem isHurwitz_map (x : Quaternion ℤ) : IsHurwitz (Quaternion.mapRingHom (Int.castRingHom ℚ) x) :=
  Or.inl ⟨x.re, x.imI, x.imJ, x.imK, rfl, rfl, rfl, rfl⟩

/-- The embedding `ℍ[ℤ] ↪ ℍ[ℚ]Hurwitz`, landing in the Hurwitz quaternions since every
integer-coordinate quaternion is Hurwitz. -/
noncomputable def emb : R_75 →+* R_74 :=
  RingHom.codRestrict (Quaternion.mapRingHom (Int.castRingHom ℚ)) R_74Subring isHurwitz_map

theorem emb_injective : Function.Injective emb :=
  fun _ _ h => Quaternion.mapRingHom_injective (Int.castRingHom ℚ) Int.cast_injective
    (congrArg Subtype.val h)

end RR_39

/-- `RINGRELATION_000039`: `RING_000075` (Lipschitz quaternions) `SUBRING_OF` `RING_000074`
(Hurwitz quaternions). -/
@[dart_ring_rel]
theorem RR_39 : SubringOf R_75 R_74 := ⟨RR_39.emb, RR_39.emb_injective⟩

end DartLean
