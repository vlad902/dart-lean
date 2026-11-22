module

public import DartLean.RingProperty

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Module.Submodule.Lattice

@[expose] public section

namespace DartLean

/-- DART's `PROP_000106`, "Ikeda-Nakayama": DART states it on the right — the left annihilator of
the intersection of two **right** ideals is the sum of their left annihilators, which in the
literature (Camillo–Nicholson–Yousif) is the *right* IN-ring condition.

Per this repo's left-handed convention we formalize the mirror, *left* IN-ring version:
the **right** annihilator of the intersection of two **left** ideals is the sum of their right
annihilators.  Left ideals are Mathlib's `Ideal R = Submodule R R`, so no `Rᵐᵒᵖ` appears
anywhere in the statement.

The equality `r.ann (B ⊓ C) = r.ann B + r.ann C` of right ideals is stated elementwise: the sum of
two additive subgroups is exactly the set of sums of their elements, so `a ∈ r.ann B + r.ann C`
unfolds to `∃ b c, b ∈ r.ann B ∧ c ∈ r.ann C ∧ a = b + c`. This avoids having to package the
annihilators as `Submodule Rᵐᵒᵖ R`. Note that the `⊇` inclusion holds in every ring; the content
is `⊆`.

DART records `symmetric = false`, so this is a plain `RingProperty`; `P_106.right` is DART's own
right-handed sentence (left annihilators of intersections of right ideals) and may genuinely
differ. -/
@[dart_property]
def P_106 : RingProperty where
  toPred R := ∀ B C : Ideal R, ∀ a : R,
    (∀ x ∈ B ⊓ C, x * a = 0) ↔
      ∃ b c : R, (∀ x ∈ B, x * b = 0) ∧ (∀ x ∈ C, x * c = 0) ∧ a = b + c
  well_defined {R S} _ _ φ h := by
    intro B C a
    -- Pull a left ideal of `S` back to a left ideal of `R` along `φ`.
    let pull : Ideal S → Ideal R := fun B => Ideal.comap (φ : R →+* S) B
    have hpull : ∀ (D : Ideal S) (x : R), x ∈ pull D ↔ φ x ∈ D := fun _ _ => Iff.rfl
    constructor
    · intro hS
      have hR : ∀ y ∈ pull B ⊓ pull C, y * φ.symm a = 0 := by
        intro y hy
        rw [Submodule.mem_inf, hpull, hpull] at hy
        have := hS (φ y) (Submodule.mem_inf.mpr hy)
        have := congrArg φ.symm this
        simpa using this
      obtain ⟨b, c, hb, hc, heq⟩ := (h (pull B) (pull C) (φ.symm a)).mp hR
      refine ⟨φ b, φ c, ?_, ?_, ?_⟩
      · intro x hx
        have hx' : φ.symm x ∈ pull B := by rw [hpull]; simpa using hx
        have := congrArg φ (hb _ hx')
        simpa using this
      · intro x hx
        have hx' : φ.symm x ∈ pull C := by rw [hpull]; simpa using hx
        have := congrArg φ (hc _ hx')
        simpa using this
      · have := congrArg φ heq
        simpa using this
    · rintro ⟨b, c, hb, hc, rfl⟩ x hx
      rw [Submodule.mem_inf] at hx
      rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

section

universe v w

theorem P_106_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P_106 : RingProperty).left R) : (P_106 : RingProperty).left S := by
  intro B C a
  let pull : Ideal S → Ideal R := fun B => Ideal.comap (φ : R →+* S) B
  have hpull : ∀ (D : Ideal S) (x : R), x ∈ pull D ↔ φ x ∈ D := fun _ _ => Iff.rfl
  constructor
  · intro hS
    have hR : ∀ y ∈ pull B ⊓ pull C, y * φ.symm a = 0 := by
      intro y hy
      rw [Submodule.mem_inf, hpull, hpull] at hy
      have := hS (φ y) (Submodule.mem_inf.mpr hy)
      have := congrArg φ.symm this
      simpa using this
    obtain ⟨b, c, hb, hc, heq⟩ := (h (pull B) (pull C) (φ.symm a)).mp hR
    refine ⟨φ b, φ c, ?_, ?_, ?_⟩
    · intro x hx
      have hx' : φ.symm x ∈ pull B := by rw [hpull]; simpa using hx
      have := congrArg φ (hb _ hx')
      simpa using this
    · intro x hx
      have hx' : φ.symm x ∈ pull C := by rw [hpull]; simpa using hx
      have := congrArg φ (hc _ hx')
      simpa using this
    · have := congrArg φ heq
      simpa using this
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- `P_106` ("Ikeda-Nakayama") is invariant under `ULift`. -/
theorem P_106.ulift_iff : RingPropertyULifts.{v, w} P_106 P_106 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P_106_transfer ULift.ringEquiv h, fun h => P_106_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
