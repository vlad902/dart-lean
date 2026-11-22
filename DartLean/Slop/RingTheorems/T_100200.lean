module

public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.RingTheorems.T_80
public import DartLean.Slop.RingTheorems.T_100174
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100200` — for a right principal ideal ring: serial ∧ Artinian ⟺ quasi-Frobenius

**Citation** (`T_100200/CITE.yaml`): C. Faith, *Algebra II: Ring Theory*, Grundlehren 191,
Springer (1976), Proposition 25.4.6B, (b) ⟺ (c), p. 238 (Köthe, Asano, Nakayama, Faith): *R is
a serial Artinian right principal ideal ring iff R is a right principal ideal QF ring.*  Faith
leaves the core step ("the equivalence of (a)–(d) for a matrix ring `Aₙ` over a completely primary
ring") as an exercise; the proof here avoids the matrix-ring reduction altogether.

**What is proved.**  `T_100200` is the entry: `P_66.right R → (serial both ∧ Artinian both ↔ QF)`.
It is assembled from two sharper halves:

* `T_100200_forward` — *right principal ideal ring ∧ left serial ∧ right Artinian ⟹ QF*
  (side codes `3 ∧ 2 ∧ 3 ⟹ 0`, no separate row).  Right seriality and left Artinianity are dropped
  from the hypotheses: they follow (right serial from `PIRSerial.P_77_left_of_isPrincipalIdealRing` on `Rᵐᵒᵖ`, left Artinian from
  `T_100174`; for the same reason the DaRT engine already derives it from `LOG.yaml` plus
  `T_100836`/`T_100174`, so it gets no row).  Proof (`PIRSerial.P_19_of_serial`): the right principal ideal ring hypothesis gives
  the *block condition* `e R f ⊆ J ⟹ e R f = 0` for idempotents (a cancellation count in `R/J`,
  `PIRSerial.mul_eq_zero_of_forall_mul_mem_jacobson`); with it, local idempotents are either
  orthogonal blocks or isomorphic, the corner socles of the local corners `eRe` agree, and the left
  socle meets every `eR` inside the right socle.  Seriality then gives Dieudonné's criterion (the
  dual of a simple module is simple or zero) elementwise, and the annihilator-length engine of
  `IkedaDuality`/`UtumiArtinianQF` yields the double-annihilator conditions on both sides.
* `T_100200_backward` — *right principal ideal ring ∧ QF ⟹ serial (both sides) ∧ Artinian (both
  sides)*: right serial from `PIRSerial.P_77_left_of_isPrincipalIdealRing` on `Rᵐᵒᵖ` (right Artinian right PIR), left serial by transporting
  uniseriality of `eR` to `Re` through `L = l(r(L))` (`PIRSerial.P_77_left_of_dual`).

`T_100200_PIR` records Faith's (a) ⟹ (c) as a corollary: *principal ideal ring (both sides) ∧ left
Artinian ⟹ QF*. -/

variable {R : Type u} [Ring R]

/-- **T_100200, generalized forward direction** (side codes `3 ∧ 2 ∧ 3 ⟹ 0`; no row): *right
principal ideal ring ∧ left serial ∧ right Artinian ⟹ quasi-Frobenius*. -/
theorem T_100200_forward :
    P_66.right R ∧ P_77.left R ∧ P_63.right R → P_19 R := by
  rintro ⟨h66, h77, h63⟩
  have : IsArtinianRing Rᵐᵒᵖ := h63
  have : IsPrincipalIdealRing Rᵐᵒᵖ := h66
  have h20 : P_20 Rᵐᵒᵖ := (inferInstance : IsSemiprimaryRing Rᵐᵒᵖ)
  have : IsArtinianRing R := T_100174 ⟨h77, (P_20.symmetric_iff R).mpr h20⟩
  exact PIRSerial.P_19_of_serial
    (PIRSerial.blockCond_of_op (PIRSerial.blockCond_of_isPrincipalIdealRing (R := Rᵐᵒᵖ))) h77
    (PIRSerial.P_77_left_of_isPrincipalIdealRing (R := Rᵐᵒᵖ))

/-- **T_100200, backward direction**: *right principal ideal ring ∧ QF ⟹ serial (both sides) ∧
Artinian (both sides)*. -/
theorem T_100200_backward : P_66.right R ∧ P_19 R →
    (P_77.left R ∧ P_77.right R) ∧ (P_63.left R ∧ P_63.right R) := by
  rintro ⟨h66, h19⟩
  obtain ⟨⟨h63l, h63r⟩, ⟨h91l, -⟩⟩ := T_80.mp h19
  have : IsArtinianRing R := h63l
  have : IsArtinianRing Rᵐᵒᵖ := h63r
  have : IsPrincipalIdealRing Rᵐᵒᵖ := h66
  exact ⟨⟨PIRSerial.P_77_left_of_dual (isLeftDualRing_iff.mp h91l),
    PIRSerial.P_77_left_of_isPrincipalIdealRing (R := Rᵐᵒᵖ)⟩, ⟨h63l, h63r⟩⟩

/-- **T_100200** as stated (Faith, Prop. 25.4.6B (b) ⟺ (c)): for a right principal ideal ring,
*serial (both sides) ∧ Artinian (both sides) ⟺ quasi-Frobenius*. -/
@[dart_ring_theorem]
theorem T_100200 :
    P_66.right R ∧ ((P_77.left R ∧ P_77.right R) ∧ (P_63.left R ∧ P_63.right R)) ↔ P_66.right R ∧ P_19 R :=
  and_congr_right_iff.mpr fun hc0 => (show P_66.right R → ((P_77.left R ∧ P_77.right R) ∧ (P_63.left R ∧ P_63.right R) ↔ P_19 R) from fun h66 => ⟨fun h => T_100200_forward ⟨h66, h.1.1, h.2.2⟩,
    fun h19 => T_100200_backward ⟨h66, h19⟩⟩) hc0

/-- Faith, Prop. 25.4.6B (a) ⟹ (c): *principal ideal ring (both sides) ∧ left Artinian ⟹ QF*
(right Artinian follows by Hopkins–Levitzki, left serial from `PIRSerial.P_77_left_of_isPrincipalIdealRing`). -/
theorem T_100200_PIR : (P_66.left R ∧ P_66.right R) ∧ P_63.left R → P_19 R := by
  rintro ⟨⟨h66l, h66r⟩, h63⟩
  have : IsArtinianRing R := h63
  have : IsPrincipalIdealRing Rᵐᵒᵖ := h66r
  have h20 : P_20 R := (inferInstance : IsSemiprimaryRing R)
  have : IsSemiprimaryRing Rᵐᵒᵖ := (P_20.symmetric_iff R).mp h20
  have h63r : IsArtinianRing Rᵐᵒᵖ := P19.isArtinianRing_of_isSemiprimaryRing inferInstance
  have : IsPrincipalIdealRing R := h66l
  exact T_100200_forward ⟨h66r, PIRSerial.P_77_left_of_isPrincipalIdealRing (R := R), h63r⟩

end DartLean
