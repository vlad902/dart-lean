module

public import DartLean.Slop.Rings.R_228.DorrohProperties
public import DartLean.Slop.Rings.R_228.Def
public import DartLean.Slop.Rings.R_228.Subsets
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

/-! # `R_228`: ring-property facts

Most of these are the case `D = ℤ` of the results on `R_221.DorrohExt D` in
`DartLean/Slop/Rings/R_228/DorrohProperties.lean`. -/

namespace DartLean

open R_221

/-- `RING_000228` is countable (`PROP_000149`). -/
@[dart_ring_property]
theorem P_149_R_228 : P_149 R_228 := inferInstanceAs (Countable (DorrohExt ℤ))

/-- `RING_000228` is Bézout (`PROP_000067`). -/
@[dart_ring_property]
theorem P_67_left_R_228 : P_67.left R_228 := DorrohExt.isBezout (D := ℤ)

/-- `RING_000228` is semihereditary (`PROP_000071`). -/
@[dart_ring_property]
theorem P_71_left_R_228 : P_71.left R_228 := DorrohExt.P_71_left (D := ℤ)

/-- `RING_000228` is not hereditary (`PROP_000070`). -/
@[dart_ring_property]
theorem not_P_70_left_R_228 : ¬ P_70.left R_228 := DorrohExt.not_P_70_left (D := ℤ)

/-- `RING_000228` is a Jacobson ring (`PROP_000125`). -/
@[dart_ring_property]
theorem P_125_R_228 : P_125 R_228 := DorrohExt.P_125_of_isJacobsonRing (D := ℤ)

/-- `RING_000228` is universally Japanese (`PROP_000139`). -/
@[dart_ring_property]
theorem P_139_R_228 : P_139 R_228 :=
  DorrohExt.P_139_of_P_139 (P_139_of_finiteType_int ℤ inferInstance)

/-- `RING_000228` is J-1 (`PROP_000141`): every localization at a prime is regular. -/
@[dart_ring_property]
theorem P_141_R_228 : P_141 R_228 := DorrohExt.P_141_of_isPrincipalIdealRing (D := ℤ)

/-- `RING_000228` lacks `I_0` (`PROP_000048`): `2R` is not contained in the Jacobson radical, as
`3` is not a unit, and its only idempotent is `0`, as its elements have even coordinates. -/
@[dart_ring_property]
theorem not_P_48_R_228 : ¬ P_48 R_228 := by
  intro h
  obtain ⟨e, he, hidem, hne⟩ := h (Ideal.span {2}) fun hle => by
    have h1 := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
      (hle (Ideal.mem_span_singleton_self 2)) 1
    have h2 := Int.isUnit_iff.mp (h1.map (DorrohExt.ev (D := ℤ) 0))
    simp only [map_add, map_one, map_mul, map_ofNat] at h2
    omega
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp he
  refine hne (DorrohExt.eq_zero_of_ev (D := ℤ) fun i => ?_)
  have h1 := IsIdempotentElem.iff_eq_zero_or_one.mp (hidem.map (DorrohExt.ev (D := ℤ) i))
  rw [map_mul, map_ofNat] at h1 ⊢
  omega

/-- `RING_000228` has zero socle (`PROP_000100`). -/
@[dart_ring_property]
theorem not_P_100_left_R_228 : ¬ P_100.left R_228 := fun h => h R_228_socle_eq

end DartLean
