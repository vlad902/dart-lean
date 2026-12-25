module

public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_7.Def

@[expose] public section

/-! # `LOG_000650`: commutative Baer rings are CS

If `P ⊓ Q = 0` in a commutative ring then `Q ≤ ann P`.  In a Baer ring `ann P = Re` with `e`
idempotent, so `1 = e + (1 - e)` splits the pair (`IsAnnSplitRing`), and Nicholson–Yousif,
Theorem 6.31 applies. -/

namespace DartLean

variable {R : Type*} [Ring R]

theorem isAnnSplitRing_of_comm_of_baer (hc : P_1 R) (hB : P_7 R) : IsAnnSplitRing R := by
  have hc' : ∀ x y : R, x * y = y * x := fun x y => hc.is_comm.comm x y
  intro P Q hPQ
  obtain ⟨e, he, hL⟩ := (P7.isCompl_iff_eq_span _).mp (hB (P : Set R))
  refine ⟨e, 1 - e, fun x hx => ?_, fun x hx => ?_, by abel⟩
  · have : e ∈ leftAnnihilator (P : Set R) := hL ▸ Ideal.mem_span_singleton_self e
    rw [hc']; exact this x hx
  · have hx' : x ∈ leftAnnihilator (P : Set R) := fun y hy =>
      (Submodule.disjoint_def.mp hPQ) _ (P.mul_mem_left x hy)
        (by rw [hc']; exact Q.mul_mem_left y hx)
    rw [hL] at hx'
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx'
    rw [mul_sub, mul_one, mul_assoc, he.eq, sub_self]

@[dart_ring_theorem]
theorem T_650 : P_1 R ∧ P_7 R → P_110.left R ∧ P_110.right R := by
  rintro ⟨hc, hB⟩
  have h : P_110.left R := fun I _ => isCSRing_of_annSplit (isAnnSplitRing_of_comm_of_baer hc hB) I
  exact ⟨h, RingProperty.right_of_isMulCommutative hc h⟩

end DartLean
