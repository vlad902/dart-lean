module

public import DartLean.Slop.Rings.R_55.Properties
public import DartLean.Ring

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_55_zeroDivisors_eq : zeroDivisors R_55 = {0} := by
  dsimp [zeroDivisors]
  ext r
  simp [mem_nonZeroDivisors_iff_ne_zero]

@[dart_ring_fact]
theorem R_55_nilpotents_eq : nilpotents R_55 = {0} := by
  dsimp [nilpotents]
  ext r
  simp [isNilpotent_iff_eq_zero]

@[dart_ring_fact]
theorem R_55_idempotents_eq : idempotents R_55 = {0, 1} := by
  dsimp [idempotents]
  ext r
  simp [IsIdempotentElem.iff_eq_zero_or_one]

theorem R_55_zmod6_eq_zero_of_forall_isUnit (t : ZMod 6) (h : ∀ v : ZMod 6, IsUnit (1 + v * t)) :
    t = 0 := by
  revert t
  decide +revert

/-- `J(R_55) = (6)`: `R_55` is semilocal with maximal ideals `(2)` and `(3)`. -/
@[dart_ring_fact]
theorem R_55_jacobson_eq :
    Ring.jacobson R_55 = Ideal.span {algebraMap ℤ R_55 (6 : ℤ)} := by
  refine le_antisymm (fun z hz => ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr six_mem_jacobson_R_55)
  have hz' := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hz)
  have h0 : R_55_red6 z = 0 := by
    refine R_55_zmod6_eq_zero_of_forall_isUnit _ fun v => ?_
    obtain ⟨w, rfl⟩ := R_55_red6_surjective v
    have := (hz' w).map R_55_red6
    simpa using this
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S_55 z
  have hs := R_55_isUnit_zmod6_of_mem_S s.property
  have hmk : R_55_red6 (IsLocalization.mk' R_55 a s) * ((s : ℤ) : ZMod 6) = (a : ZMod 6) := by
    have h2 := congrArg R_55_red6 (IsLocalization.mk'_spec R_55 a s)
    rwa [map_mul, R_55_red6_algebraMap, R_55_red6_algebraMap] at h2
  rw [h0, zero_mul] at hmk
  obtain ⟨b, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 6).mp hmk.symm
  rw [Ideal.mem_span_singleton']
  refine ⟨IsLocalization.mk' R_55 b s, ?_⟩
  change IsLocalization.mk' R_55 b s * algebraMap ℤ R_55 6 = IsLocalization.mk' R_55 _ s
  symm
  rw [IsLocalization.mk'_eq_iff_eq_mul, mul_right_comm, IsLocalization.mk'_spec]
  push_cast
  ring

/-- An element of `ℤ_S` is a unit iff its reduction mod `6` is a unit. -/
theorem R_55_mem_units_iff (u : R_55) : u ∈ units R_55 ↔ IsUnit (R_55_red6 u) :=
  ⟨fun h => h.map R_55_red6, R_55_isUnit_of_isUnit_red6⟩

/-- `units R_55` as a set (`R_55_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_55_units_eq :
    (units R_55 : Set R_55) = {u : R_55 | IsUnit (R_55_red6 u)} :=
  Set.ext fun y => R_55_mem_units_iff (u := y)

end DartLean
