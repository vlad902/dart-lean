module

public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100514` — a co-Hopfian domain is a division ring

**Citation:** K. Varadarajan, *Hopfian and co-Hopfian objects*, Publ. Mat. 36 (1992)
(`T_100514/CITE.yaml`), Proposition 1.4 (`A` is co-Hopfian in `A`-mod iff every left regular
element is a unit) and the consequence drawn from it in the introduction (p. 294): a not
necessarily commutative domain is co-Hopfian in `A`-mod as well as `mod`-`A` iff it is a
skew field.

Proof: in a domain every nonzero element is left and right regular, so co-Hopficity on *one*
side already makes it a unit.

**Strengthening.** The rule (proposed as a noncommutative version of `T_100495`) is proved as an
`↔`, with co-Hopfian on one side only (Varadarajan states both sides).  The converse direction
(a division ring is a co-Hopfian domain) is already derivable in DaRT. -/

variable {R : Type u} [Ring R]

/-- A domain that is co-Hopfian on the left is a division ring. -/
theorem P_2_of_P_8_of_P_83_left (S : Type u) [Ring S] (hd : P_8 S) (hc : P_83.left S) :
    P_2 S := by
  have hd' : IsDomain S := hd
  refine ⟨inferInstance, fun x hx => hc x fun y hy => ?_⟩
  exact (mul_eq_zero.mp hy).resolve_right hx

/-- **T_100514** (DaRT side codes `0 ∧ 4 ⟺ 0`): a domain that is co-Hopfian on the left or on the
right is a division ring, and conversely. -/
@[dart_ring_theorem]
theorem T_100514 : P_8 R ∧ (P_83.left R ∨ P_83.right R) ↔ P_2 R := by
  constructor
  · rintro ⟨hd, hl | hr⟩
    · exact P_2_of_P_8_of_P_83_left R hd hl
    · exact (SymmetricRingProperty.symmetric_iff' R P_2).mpr
        (P_2_of_P_8_of_P_83_left Rᵐᵒᵖ ((SymmetricRingProperty.symmetric_iff' R P_8).mp hd) hr)
  · rintro ⟨hnt, hu⟩
    have hnz : NoZeroDivisors R := ⟨fun {a b} hab => by
      by_contra h
      push Not at h
      obtain ⟨u, rfl⟩ := hu a h.1
      exact h.2 (by simpa using congrArg ((↑u⁻¹ : R) * ·) hab)⟩
    refine ⟨NoZeroDivisors.to_isDomain R, Or.inl fun x hx => hu x fun h0 => ?_⟩
    exact one_ne_zero (hx 1 (by rw [h0, mul_zero]))

end DartLean
