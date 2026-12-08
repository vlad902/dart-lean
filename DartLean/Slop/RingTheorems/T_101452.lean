module

public import DartLean.Slop.FPF.DistributiveFPFColon
public import DartLean.Slop.RingProperties.P_90.Meta
public import DartLean.Slop.RingTheorems.T_100284
public import DartLean.Slop.RingTheorems.T_114
public import DartLean.Slop.RingProperties.P_31.Meta

@[expose] public section

/-! # Distributive FPF rings with regular top and DCC on opposite annihilators

In each uniform central factor of the opposite ring, the right annihilators
of elements of an ordered colon form a chain. A nonzero annihilator can be
strictly decreased by choosing a colon coefficient that acts nontrivially
on one of its nonzero elements. The chain condition therefore forces a
coefficient with zero right annihilator, giving left Bézout and left
distributivity.

Distributivity and the annihilator condition already give orthogonal
finiteness, so regularity of the Jacobson quotient suffices in place of
semilocality. Regular top supplies stable range one because distributivity
gives quasi-duo, and also gives Bézout on the original distributive side.

No published source for the exact implication is known. Faticoni
(1988, Theorem 2.6) and Tuganbaev (1995, Remark 1 and 2002, Lemma 2.1(3))
supply related steps only.
-/

namespace DartLean

open MulOpposite DistributiveFPFColon

universe u

variable {R : Type u} [Ring R]

private theorem exists_regular_colon_of_dcc (hd : P_104.right R) (hfpf : P_79.left R)
    (h85 : P_85.left R) (hu : P_105.right R) (h90 : P_90.right R)
    {u v : R} (h : rightAnn u ≤ rightAnn v) :
    ∃ b ∈ colon u v, ∀ x : R, b * x = 0 → x = 0 := by
  classical
  by_contra! hbad
  have step (b : colon u v) : ∃ c : colon u v, rightAnn c.val < rightAnn b.val := by
    obtain ⟨x, hx, hx0⟩ := hbad b.val b.property
    obtain ⟨c, hc, hcx⟩ := colon_detects hfpf h85 h hx0
    have hn : ¬ rightAnn b.val ≤ rightAnn c := fun hc' =>
      hcx (mem_rightAnn.mp (hc' (mem_rightAnn.mpr hx)))
    exact ⟨⟨c, hc⟩, lt_of_le_not_ge ((rightAnn_total hd hu c b.val).resolve_right hn) hn⟩
  choose next hnext using step
  let f : ℕ → colon u v := fun n => next^[n] 0
  have hf (n : ℕ) : rightAnn (f (n + 1)).val < rightAnn (f n).val := by
    simpa [f, Function.iterate_succ_apply'] using hnext (f n)
  obtain ⟨n, hn⟩ := h90 (fun n => (rightAnn (f n).val : Set Rᵐᵒᵖ))
    (fun n => ⟨{op (f n).val}, rfl⟩) (fun n => (hf n).le)
  exact (hf n).not_ge hn

/-- The working orientation, with left FPF and right distributivity. -/
theorem T_101452_mirror [Nontrivial R] :
    P_31 R ∧ P_104.right R ∧ P_79.left R ∧ P_90.right R →
      P_104.left R ∧ P_67.left R := by
  rintro ⟨htop, hd, hfpf, h90⟩
  have h39 := T_114 (Or.inr (T_100284 ⟨hd, h90⟩))
  have hb := bezout_of_finite_blocks h39 hd hfpf fun he _ i hd' hfpf' hu h85' => by
    have h90' : P_90.right (he.idem i).Corner :=
      P_90.well_defined (RingRelationMeta.cornerOp (he.idem i)).symm
        (MP_7_P_90 (RingRelationMeta.idemOp (he.idem i)) h90)
    exact bezout_of_regular_top_colons (MP_7_P_31 (he.idem i) htop) hd' hu fun _ _ h =>
      exists_regular_colon_of_dcc hd' hfpf' h85' hu h90' h
  exact ⟨distrib_of_bezout hd hb, hb⟩

/-- A left distributive right FPF ring with regular Jacobson quotient and DCC on left
annihilators is right distributive and right Bézout. -/
@[dart_ring_theorem]
theorem T_101452 [Nontrivial R] :
    P_31 R ∧ P_104.left R ∧ P_79.right R ∧ P_90.left R →
      P_104.right R ∧ P_67.right R := by
  rintro ⟨htop, hd, hfpf, h90⟩
  exact T_101452_mirror (R := Rᵐᵒᵖ) ⟨P_31.symmetric htop, RingProperty.right_op_of_left R hd,
    hfpf, RingProperty.right_op_of_left R h90⟩

end DartLean
