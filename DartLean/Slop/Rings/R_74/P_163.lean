module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_74.Def

@[expose] public section

open Quaternion

namespace DartLean

/-- Quaternion conjugation preserves the Hurwitz condition: it negates the three imaginary
coordinates, which maps `ℤ` to `ℤ` and `ℤ + 1/2` to `ℤ + 1/2`. -/
theorem isHurwitz_star {x : Quaternion ℚ} (hx : IsHurwitz x) : IsHurwitz (star x) := by
  rcases hx with ⟨a, b, c, d, hr, hi, hj, hk⟩ | ⟨a, b, c, d, hr, hi, hj, hk⟩
  · exact Or.inl ⟨a, -b, -c, -d, by simp [hr], by simp [hi],
      by simp [hj], by simp [hk]⟩
  · refine Or.inr ⟨a, -b - 1, -c - 1, -d - 1, ?_, ?_, ?_, ?_⟩ <;>
      simp [hr, hi, hj, hk] <;> ring

/-- **Quaternion conjugation is an involutive anti-automorphism of the Hurwitz quaternions.**
This is DART's recorded reason for `PROP_000163` on `RING_000074`: *"Regular quaternion
conjugation"*. -/
@[instance_reducible]
def R_74.starRing : StarRing R_74 where
  star x := ⟨star (x : Quaternion ℚ), isHurwitz_star x.property⟩
  star_involutive x := Subtype.ext (star_star (x : Quaternion ℚ))
  star_mul x y := Subtype.ext (star_mul (x : Quaternion ℚ) (y : Quaternion ℚ))
  star_add x y := Subtype.ext (star_add (x : Quaternion ℚ) (y : Quaternion ℚ))

/-- **`PROP_000163` ("involutive") for `RING_000074`**, the Hurwitz quaternions. -/
@[dart_ring_property]
theorem P_163_R_74 : P_163 R_74 := ⟨R_74.starRing⟩

end DartLean
