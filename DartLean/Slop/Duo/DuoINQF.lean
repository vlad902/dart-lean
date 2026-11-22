module

public import DartLean.Slop.Duo.DuoINArtinian
public import DartLean.Slop.RingTheorems.T_7
public import DartLean.Slop.RingTheorems.T_157
public import DartLean.Slop.RingTheorems.T_158
public import DartLean.Slop.RingTheorems.T_100129
public import DartLean.Slop.RingTheorems.T_100155
public import DartLean.Slop.RingTheorems.T_100586
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

/-! # Local left duo right IN rings with T-nilpotent radical are QF

* `DuoIN.P_19_of_isArtinianRing`: a local, left Artinian, left duo, right IN ring is QF.  This is
  the chain DaRT's engine already derives: right IN ⟹ right quasi-continuous (`T_158`) ⟹ right CS
  (`T_157`) ⟹ left CS (`T_100586`, left duo); local + Artinian gives orthogonal finiteness and right
  co-Hopficity, hence right continuity (`T_100129`); left Artinian gives ACC on right annihilators
  (`T_7`); and right continuous ∧ left CS ∧ ACC on right annihilators ⟹ QF (`T_100155`).
* `DuoIN.P_19_of_tnil`: the same with "left Artinian" replaced by "`J` left T-nilpotent", through
  `DuoIN.Setting.isArtinianRing`.
-/

universe u

namespace DartLean

namespace DuoIN

open MulOpposite

variable {R : Type u} [Ring R] [IsLocalRing R]

/-- A local ring has no infinite family of nonzero orthogonal idempotents. -/
theorem P_39_of_isLocalRing : P_39 R := by
  rintro ⟨e, he, hne⟩
  have h1 : ∀ n, e n = 1 := fun n =>
    ((he.idem n).eq_zero_or_eq_one_of_isLocalRing).resolve_left (hne n)
  have : e 0 * e 1 = 0 := he.ortho (show (0 : ℕ) ≠ 1 by decide)
  rw [h1, h1, one_mul] at this
  exact one_ne_zero this

/-- A local Artinian ring is right co-Hopfian (`P_83.right`): a nonunit `x` is nilpotent, so
`x x^{k-1} = 0` for the least `k` with `xᵏ = 0`. -/
theorem P_83_right_of_isArtinianRing [IsArtinianRing R] : P_83.right R := by
  intro x hx
  by_contra hxu
  obtain ⟨N, hN⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson R))
  have hxJ : x.unop ∈ Ring.jacobson R :=
    TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr (by simpa using hxu)
  have hex : ∃ k, x.unop ^ k = 0 := ⟨N, by
    have := Ideal.pow_mem_pow hxJ N
    rwa [hN, Submodule.zero_eq_bot, Submodule.mem_bot] at this⟩
  classical
  set k := Nat.find hex
  have hk : x.unop ^ k = 0 := Nat.find_spec hex
  have hk0 : k ≠ 0 := fun h => by
    rw [h, pow_zero] at hk
    exact one_ne_zero hk
  have hmin : x.unop ^ (k - 1) ≠ 0 := Nat.find_min hex (by omega)
  apply hmin
  have := hx (op (x.unop ^ (k - 1))) (by
    apply unop_injective
    rw [unop_mul, unop_op, unop_zero, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0),
      hk])
  simpa using congrArg unop this

/-- **Local, left Artinian, left duo, right IN ⟹ QF** (the chain of base rules). -/
theorem P_19_of_isArtinianRing [IsArtinianRing R] (h84 : P_84.left R) (h106 : P_106.right R) :
    P_19 R := by
  have h109r : P_109.right R := T_158 (R := Rᵐᵒᵖ) h106
  have h110r : P_110.right R := T_157 (R := Rᵐᵒᵖ) h109r
  have h110l : P_110.left R := T_100586 ⟨h84, h110r⟩
  have h63 : P_63.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op (P := P_63) R).mp ‹IsArtinianRing R›
  have h89r : P_89.right R := T_7 (R := Rᵐᵒᵖ) h63
  have h92r : P_92.right R :=
    (T_100129.mpr ⟨h109r, P_39_of_isLocalRing, P_83_right_of_isArtinianRing⟩).2
  have h110 : P_110.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op (P := P_110) R).mp h110l
  exact (SymmetricRingProperty.symmetric_iff R P_19).mpr (T_100155 (R := Rᵐᵒᵖ) ⟨h92r, h110, h89r⟩)

/-- **Local, left duo, right IN, `J` left T-nilpotent ⟹ QF** -/
theorem P_19_of_tnil (h84 : P_84.left R) (h106 : P_106.right R) (hT : TNil R) : P_19 R := by
  obtain ⟨s, hs0, hsJ⟩ := exists_kasch_of_tnil hT
  have : IsArtinianRing R := (Setting.mk s hs0 hsJ h84 h106).isArtinianRing hT
  exact P_19_of_isArtinianRing h84 h106

end DuoIN

end DartLean
