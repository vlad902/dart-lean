module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_95.Def

@[expose] public section

namespace DartLean

/-- `R_69toRat : R_69 →+* ℚ` is injective: both `algebraMap ℤ R_69` and `Int.castRingHom ℚ` are
injective, and `R_69toRat` agrees with the latter after precomposing with the former. -/
theorem R_69toRat_injective : Function.Injective R_69toRat := by
  unfold R_69toRat
  rw [IsLocalization.lift_injective_iff]
  intro x y
  rw [R_69_algebraMap_injective.eq_iff]
  constructor
  · rintro rfl; rfl
  · intro h
    have h' : (x : ℚ) = (y : ℚ) := by simpa using h
    exact_mod_cast h'

/-- The constant-sequence embedding `R_69 → ℕ → ℚ`, landing in `EvConst S_95` since `S_95` is
literally the range of `R_69toRat`. -/
noncomputable def RR_48.incl : R_69 →+* R_95 :=
  RingHom.codRestrict ((Pi.constRingHom ℕ ℚ).comp R_69toRat) (EvConst S_95)
    (fun r => mem_EvConst.mpr ⟨R_69toRat r, ⟨r, rfl⟩, 0, fun _ _ => rfl⟩)

theorem RR_48.incl_injective : Function.Injective RR_48.incl := by
  rw [RR_48.incl, RingHom.injective_codRestrict]
  intro r r' h
  exact R_69toRat_injective (congrFun h 0)

/-- `RINGRELATION_000048`: `RING_000069` (`ℤ_{(2)}`) `SUBRING_OF` `RING_000095` (reduced exchange
ring which is not semiregular, `R(ℚ, ℤ_{(2)})`). `ℤ_{(2)} = R_69` embeds in `ℚ` via `R_69toRat`,
and the constant sequences at values of `ℤ_{(2)} = S_95` all lie in `R_95 = EvConst S_95`. -/
@[dart_ring_rel]
theorem RR_48 : SubringOf R_69 R_95 :=
  ⟨RR_48.incl, RR_48.incl_injective⟩

end DartLean
