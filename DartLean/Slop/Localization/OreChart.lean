module

public import Mathlib.RingTheory.OreLocalization.Ring

@[expose] public section

/-! # Recognizing an Ore localization by fractions in a ring extension -/

namespace DartLean

open OreLocalization
open scoped OreLocalization

universe u v

variable {R : Type u} [Ring R]

/-- An injective extension inverting `T` in which every element is a left fraction. -/
structure OreChart (T : Submonoid R) (B : Type v) [Ring B] where
  hom : R →+* B
  injective : Function.Injective hom
  isUnit : ∀ s : T, IsUnit (hom s)
  leftFraction : ∀ b : B, ∃ s : T, ∃ a : R, hom s * b = hom a

namespace OreChart

variable {T : Submonoid R} {B : Type v} [Ring B] (c : OreChart T B)

include c in
theorem exists_ore_eq (r : R) (s : T) : ∃ t : T, ∃ a : R, (t : R) * r = a * (s : R) := by
  let u := (c.isUnit s).unit
  obtain ⟨t, a, h⟩ := c.leftFraction (c.hom r * ↑u⁻¹)
  refine ⟨t, a, c.injective ?_⟩
  rw [map_mul, map_mul, ← h, mul_assoc (c.hom t), mul_assoc (c.hom r),
    ← (c.isUnit s).unit_spec, Units.inv_mul, mul_one]

/-- The extension witnesses the left Ore condition on the proposed denominators. -/
@[instance_reducible]
noncomputable def oreSet : OreSet T where
  ore_right_cancel r a s h := by
    refine ⟨1, ?_⟩
    rw [Submonoid.coe_one, one_mul, one_mul]
    apply c.injective
    apply (c.isUnit s).mul_right_cancel
    simpa [map_mul] using congrArg c.hom h
  oreNum r s := (c.exists_ore_eq r s).choose_spec.choose
  oreDenom r s := (c.exists_ore_eq r s).choose
  ore_eq r s := (c.exists_ore_eq r s).choose_spec.choose_spec

section Equiv

variable [OreSet T]

noncomputable def unitMap : T →* Bˣ :=
  IsUnit.liftRight (c.hom.toMonoidHom.comp T.subtype) c.isUnit

/-- The canonical extension map out of the Ore localization. -/
noncomputable def fromLocalization : OreLocalization T R →+* B :=
  universalHom c.hom c.unitMap fun s =>
    (IsUnit.coe_liftRight (c.hom.toMonoidHom.comp T.subtype) c.isUnit s).symm

@[simp]
theorem fromLocalization_numerator (r : R) :
    c.fromLocalization (numeratorHom r) = c.hom r :=
  universalHom_commutes _ _ _

theorem fromLocalization_oreDiv (r : R) (s : T) :
    c.fromLocalization (r /ₒ s) = (↑(c.unitMap s)⁻¹ : B) * c.hom r :=
  universalHom_apply _ _ _

theorem fromLocalization_injective : Function.Injective c.fromLocalization := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
  induction q with
  | _ r s =>
    rw [c.fromLocalization_oreDiv] at hq
    have hr : r = 0 := c.injective ((c.unitMap s)⁻¹.isUnit.mul_left_cancel
      (by rw [hq, map_zero, mul_zero]))
    subst r
    simp

theorem fromLocalization_surjective : Function.Surjective c.fromLocalization := by
  intro b
  obtain ⟨s, r, hr⟩ := c.leftFraction b
  refine ⟨r /ₒ s, ?_⟩
  rw [c.fromLocalization_oreDiv, ← hr]
  change (↑(c.unitMap s)⁻¹ : B) * ((c.unitMap s : B) * b) = b
  rw [← mul_assoc, Units.inv_mul, one_mul]

/-- The chart is canonically isomorphic to the Ore localization. -/
noncomputable def equiv : OreLocalization T R ≃+* B :=
  RingEquiv.ofBijective c.fromLocalization
    ⟨c.fromLocalization_injective, c.fromLocalization_surjective⟩

@[simp]
theorem equiv_numerator (r : R) : c.equiv (numeratorHom r) = c.hom r :=
  c.fromLocalization_numerator r

end Equiv

/-- Rename the denominators by an automorphism of the source ring. -/
def comp (e : R ≃+* R) : OreChart (T.map e.toRingHom) B where
  hom := c.hom.comp e.symm.toRingHom
  injective := c.injective.comp e.symm.injective
  isUnit s := by
    obtain ⟨t, ht, h⟩ := s.property
    change IsUnit (c.hom (e.symm s))
    rw [← h]
    change IsUnit (c.hom (e.symm (e t)))
    rw [e.symm_apply_apply]
    exact c.isUnit ⟨t, ht⟩
  leftFraction b := by
    obtain ⟨s, a, h⟩ := c.leftFraction b
    refine ⟨⟨e s, ⟨s, s.property, rfl⟩⟩, e a, ?_⟩
    change c.hom (e.symm (e s)) * b = c.hom (e.symm (e a))
    rwa [e.symm_apply_apply, e.symm_apply_apply]

theorem rightFractions_comp (e : R ≃+* R)
    (h : ∀ b : B, ∃ d : R, IsUnit (c.hom d) ∧ ∃ a : R, b * c.hom d = c.hom a) :
    ∀ b : B, ∃ d : R, IsUnit ((c.comp e).hom d) ∧ ∃ a : R, b * (c.comp e).hom d = (c.comp e).hom a := by
  intro b
  obtain ⟨d, hd, a, ha⟩ := h b
  refine ⟨e d, ?_, e a, ?_⟩
  · change IsUnit (c.hom (e.symm (e d)))
    rwa [e.symm_apply_apply]
  · change b * c.hom (e.symm (e d)) = c.hom (e.symm (e a))
    rwa [e.symm_apply_apply, e.symm_apply_apply]

end OreChart

end DartLean
