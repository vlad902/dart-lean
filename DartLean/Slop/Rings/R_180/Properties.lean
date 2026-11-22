module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_180.Def
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Data.Rat.Encodable
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_8.Def

@[expose] public section

/-! # `R_180`: ring-property facts

Proofs of `P_m` facts about `R_180` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

def R_180_qI : Quaternion ℚ := ⟨0, 1, 0, 0⟩
def R_180_qJ : Quaternion ℚ := ⟨0, 0, 1, 0⟩

@[dart_ring_property]
theorem not_P_1_R_180 : ¬ P_1 R_180 := by
  dsimp [P_1, R_180]
  rintro ⟨h⟩
  have heq := h.comm R_180_qI R_180_qJ
  have h1 : (R_180_qI * R_180_qJ).imK = 1 := by rw [Quaternion.imK_mul]; norm_num [R_180_qI, R_180_qJ]
  have h2 : (R_180_qJ * R_180_qI).imK = -1 := by rw [Quaternion.imK_mul]; norm_num [R_180_qI, R_180_qJ]
  rw [heq] at h1
  rw [h1] at h2
  norm_num at h2

end

section

/-- DART records `PROP_000063` (Artinian) as **true on the left** for `RING_000180`.  `R_180` is
the rational quaternions `ℍ[ℚ]`, a division ring (`P_2_R_180`), and a division ring is left
Artinian: its only left ideals are `⊥` and `⊤`. -/
@[dart_ring_property]
theorem P_63_left_R_180 : P_63.left R_180 := inferInstanceAs (IsArtinianRing R_180)

/-- The same **on the right** (`P_63.right R = IsArtinianRing Rᵐᵒᵖ`): `R_180ᵐᵒᵖ` is again a
division ring. -/
@[dart_ring_property]
theorem P_63_right_R_180 : P_63.right R_180 := inferInstanceAs (IsArtinianRing R_180ᵐᵒᵖ)

end

section

@[dart_ring_property]
theorem P_149_R_180 : P_149 R_180 := by
  dsimp [P_149, R_180]
  have e : Quaternion ℚ ≃ ℚ × ℚ × ℚ × ℚ := ⟨fun x => (x.re, x.imI, x.imJ, x.imK),
    fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  exact Countable.of_equiv _ e.symm

end

section

/-- `RING_000180` (the rational quaternions) is **involutive** (`PROP_000163`, `true`): quaternion
conjugation is Mathlib's `StarRing` instance. -/
@[dart_ring_property]
theorem P_163_R_180 : P_163 R_180 := ⟨(inferInstance : StarRing (Quaternion ℚ))⟩

end

/-- **`PROP_000008` (domain) for `RING_000180`**. -/
@[dart_ring_property]
theorem P_8_R_180 : P_8 R_180 :=
  (inferInstance : IsDomain R_180)

end DartLean
