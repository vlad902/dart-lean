module

public import DartLean.Slop.Duo.DuoDualMaximal
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.RingTheorems.T_170
public import DartLean.Slop.RingTheorems.T_100168
public import DartLean.Slop.RingTheorems.T_102
public import DartLean.Slop.RingTheorems.T_131

@[expose] public section

namespace DartLean

/-! # Exchange and left Kasch in left duo, right dual rings

Right duality supplies a nonzero element whose right annihilator is the given maximal left ideal
and whose left annihilator is also maximal. If these ideals differ, exchange splits unity into
idempotents in the two ideals. Centrality forces both idempotents into the right annihilator,
contradicting its properness. Conversely, right duality and left Kasch imply semiperfectness,
hence exchange.

The equivalence strengthens the implication from exchange to left Kasch. No published
source for that implication is known.
-/

variable {R : Type*} [Ring R]

/-- In a left duo, right dual ring, exchange implies left Kasch. -/
theorem p81_left_of_duo_dual_exchange (hduo : P_84.left R) (hdual : P_91.right R)
    (hex : P_47 R) : P_81.left R := by
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  obtain ⟨s, hs, hr, hl⟩ := DuoDualKasch.exists_elem hduo hdual hm
  let n := leftAnnihilator ({s} : Set R)
  have hn : n ≤ m := by
    intro a ha
    by_contra ham
    obtain ⟨b, v, hb, hsum⟩ := DuoDualKasch.exists_eq_add_mul_of_not_mem hm ham
    have hna : v * a ∈ n := n.mul_mem_left v ha
    obtain ⟨r, t, he, -, hrt⟩ := hex (v * a) b (by rw [add_comm, ← hsum])
    have := hduo n
    have := hduo m
    have her : (v * a) * r ∈ n := n.mul_mem_right r hna
    have hzero : ((v * a) * r) * s = 0 := by
      simpa [n] using her
    have hem : (v * a) * r ∈ m :=
      (hr _).1 ((T_170_idempotent_central_of_duo_left hduo he.eq s).symm.trans hzero)
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (hrt ▸ m.add_mem hem (m.mul_mem_right t hb)))
  have hnm : n = m := hl.eq_of_le hm.ne_top hn
  refine ⟨s, hs, fun x hx => ?_⟩
  have : x ∈ n := hnm.symm ▸ hx
  simpa [n] using this

/-- For left duo, right dual rings, exchange is equivalent to left Kasch. -/
@[dart_ring_theorem]
theorem T_101393 : P_84.left R ∧ P_91.right R ∧ P_47 R ↔
    P_84.left R ∧ P_91.right R ∧ P_81.left R := by
  constructor
  · rintro ⟨hduo, hdual, hex⟩
    exact ⟨hduo, hdual, p81_left_of_duo_dual_exchange hduo hdual hex⟩
  · rintro ⟨hduo, hdual, hkasch⟩
    exact ⟨hduo, hdual, T_131 (T_102 (T_100168 ⟨hdual, hkasch⟩).1)⟩

/-- The opposite-ring equivalence. -/
theorem T_101393_mirror : P_84.right R ∧ P_91.left R ∧ P_47 R ↔
    P_84.right R ∧ P_91.left R ∧ P_81.right R := by
  rw [RingProperty.right_iff_left_op R (P := P_84), RingProperty.left_iff_right_op R (P := P_91),
    RingProperty.right_iff_left_op R (P := P_81), show P_47 R ↔ P_47 Rᵐᵒᵖ from P_47.symmetric_iff R]
  exact T_101393

end DartLean
