module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_164.Def
public import DartLean.Slop.Rings.R_139.Def

@[expose] public section

namespace DartLean

/-- The reduction `ℤ/8 → ℤ/4`, read as a `ℤ/8`-linear map `ℤ/8 →ₗ[ℤ/8] ℤ/4` (`ℤ/8` acting on
itself by multiplication, and on `ℤ/4` through `ZMod4_module_ZMod8`, i.e. through this very
map). -/
noncomputable def RR_15.f : ZMod 8 →ₗ[ZMod 8] ZMod 4 where
  toFun := ZMod.castHom (show (4 : ℕ) ∣ 8 by norm_num) (ZMod 4)
  map_add' := map_add _
  map_smul' r x := (ZMod.castHom (show (4 : ℕ) ∣ 8 by norm_num) (ZMod 4)).map_mul r x

/-- The induced trivial-extension algebra map `R_139 = T(ℤ/8,ℤ/8) →ₐ[ℤ/8] T(ℤ/8,ℤ/4) = R_164`,
functorial in the off-diagonal module (`TrivSqZeroExt.map`). -/
noncomputable def RR_15.g := TrivSqZeroExt.map RR_15.f

theorem RR_15.g_surjective : Function.Surjective RR_15.g := by
  rintro y
  obtain ⟨m, hm⟩ := ZMod.castHom_surjective (show (4 : ℕ) ∣ 8 by norm_num)
    (TrivSqZeroExt.snd y)
  refine ⟨(⟨TrivSqZeroExt.fst y, m⟩ : R_139), TrivSqZeroExt.ext ?_ ?_⟩
  · exact TrivSqZeroExt.fst_map RR_15.f _
  · exact (TrivSqZeroExt.snd_map RR_15.f _).trans hm

/-- `RINGRELATION_000015`: `RING_000164` (`ℤ[X]/(X²,4X,8) = T(ℤ/8,ℤ/4)`) `IMAGE_OF`
`RING_000139` (`ℤ[X]/(X²,8) = T(ℤ/8,ℤ/8)`). The functorial map induced by the reduction
`ℤ/8 → ℤ/4` on the off-diagonal entry is surjective. -/
@[dart_ring_rel]
theorem RR_15 : ImageOf R_164 R_139 :=
  ⟨RR_15.g.toRingHom, RR_15.g_surjective⟩

end DartLean
