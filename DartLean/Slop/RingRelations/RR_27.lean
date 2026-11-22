module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_6.Def
public import DartLean.Slop.Rings.R_36.Def

@[expose] public section

namespace DartLean

namespace RR_27

/-- Every coefficient of `Polynomial.mapRingHom (Int.castRingHom ℚ) p` comes from an integer, in
particular its constant term does, so the map lands in `ℤ + xℚ[x]`. -/
theorem map_mem (p : Polynomial ℤ) :
    Polynomial.mapRingHom (Int.castRingHom ℚ) p ∈ R_36 :=
  ⟨p.coeff 0, by rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]; rfl⟩

/-- `ℤ[x] → ℤ + xℚ[x]`, the inclusion induced by `ℤ ↪ ℚ`. -/
noncomputable def emb : Polynomial ℤ →+* R_36 :=
  (Polynomial.mapRingHom (Int.castRingHom ℚ)).codRestrict R_36 map_mem

theorem emb_injective : Function.Injective emb :=
  RingHom.injective_codRestrict.mpr (Polynomial.map_injective _ Int.cast_injective)

end RR_27

/-- `RINGRELATION_000027`: `RING_000006` (`ℤ[x]`) `SUBRING_OF` `RING_000036` (`ℤ + xℚ[x]`).
The map is `ℤ[x] → ℚ[x]` induced by `ℤ ↪ ℚ`, corestricted to `ℤ + xℚ[x]` (every coefficient of
the image is already an integer). -/
@[dart_ring_rel]
theorem RR_27 : SubringOf R_6 R_36 :=
  ⟨RR_27.emb, RR_27.emb_injective⟩

end DartLean
