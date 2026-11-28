module

public import DartLean.Slop.RingTheorems.T_31
public import DartLean.Slop.RingTheorems.T_39
public import DartLean.Slop.RingTheorems.T_59
public import DartLean.Slop.RingTheorems.T_124
public import DartLean.Slop.RingTheorems.T_169

@[expose] public section

namespace DartLean

/-! # Strong regularity from the Rickart and co-Hopfian conditions

In an Abelian left Rickart ring, write the left annihilator of `a` as `Re` with
`e` a central idempotent. Multiplication by `e` shows that `a + e` has zero
left annihilator, so left co-Hopfianity makes it a unit. The formula
`a = (a + e) * (1 - e)` gives a von Neumann inverse. The converse follows
from the Rickart and co-Hopfian properties of strongly regular rings.

The forward implication has a direct proof below; no published source for it is known.
-/

variable {R : Type*} [Ring R]

/-- Strong regularity is equivalent to being Abelian, left Rickart and left co-Hopfian. -/
@[dart_ring_theorem]
theorem T_101494 : P_40 R ∧ P_72.left R ∧ P_83.left R ↔ P_12 R := by
  constructor
  · rintro ⟨habel, hrickart, hcohopfian⟩
    apply T_169.mpr ⟨habel, ?_⟩
    intro a
    obtain ⟨J, hJ⟩ := hrickart a
    obtain ⟨e, he, hspan⟩ := exists_isIdempotentElem_span_eq_of_isCompl hJ
    have hmem (y : R) : y * a = 0 ↔ ∃ r : R, r * e = y := by
      rw [← Ideal.mem_span_singleton', ← hspan]
      simp
    have hea : e * a = 0 := (hmem e).2 ⟨1, one_mul e⟩
    have hae : a * e = 0 := (habel e he a).symm.trans hea
    obtain ⟨u, hu⟩ := hcohopfian (a + e) fun y hy => by
      have hye : y * e = 0 := by
        simpa [mul_assoc, add_mul, hae, he.eq] using congrArg (fun z => z * e) hy
      obtain ⟨r, rfl⟩ := (hmem y).1 (by simpa [mul_add, hye] using hy)
      simpa [mul_assoc, he.eq] using hye
    have hsplit : (u : R) * (1 - e) = a := by
      rw [hu, mul_sub, mul_one, add_mul, hae, he.eq, zero_add, add_sub_cancel_right]
    refine ⟨↑u⁻¹, ?_⟩
    calc
      a = a * (1 - e) := by rw [mul_sub, mul_one, hae, sub_zero]
      _ = a * ↑u⁻¹ * a := by
        have hinv : (↑u⁻¹ : R) * a = 1 - e := by
          rw [← hsplit, Units.inv_mul_cancel_left]
        rw [mul_assoc, hinv]
  · intro h
    obtain ⟨habel, hregular⟩ := T_169.mp h
    exact ⟨habel, T_59 (T_31 hregular).1, (T_124 (T_39 h)).1⟩

/-- Right-handed form of the strong regularity characterization. -/
theorem T_101494_right : P_40 R ∧ P_72.right R ∧ P_83.right R ↔ P_12 R := by
  simpa only [← SymmetricRingProperty.symmetric_iff' R P_40,
    ← SymmetricRingProperty.symmetric_iff' R P_12] using (T_101494 (R := Rᵐᵒᵖ))

end DartLean
