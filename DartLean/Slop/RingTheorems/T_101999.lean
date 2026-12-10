module

public import DartLean.Slop.ChainConditions.AnnihilatorNilpotentQuotient
public import DartLean.Slop.Divisibility.BezoutSemiprimeAnnihilators
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.RingProperties.P_67.Meta
public import DartLean.Slop.Socle.MarkovMaxPICoreRing
public import Mathlib.RingTheory.Idempotents

@[expose] public section

/-! # Left Bézout with bilateral annihilator ACC implies compressible

Herstein–Small gives a nilpotent prime radical. Its semiprime quotient inherits both
annihilator ACCs and is left Goldie. The trace of an idempotent in the quotient has a central
idempotent generator by `BezoutCompressible.exists_central_of_goldie`. The generator lifts
across the radical, and the Bézout argument on the two off-diagonal corners makes the lift
central. The trace then has a central identity in the original ring.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

namespace BezoutAnnihilatorCompressible

open Corner

/-- Lift the central generator of the trace ideal across the prime radical. -/
theorem p144 (hb : P_67.left R) (hl : P_89.left R) (hr : P_89.right R) : P_144 R := by
  classical
  let : IsBezout R := hb
  let : IsDedekindFiniteMonoid R := T_151 (T_118 (Or.inl hl))
  let N := (primeRadical R).asIdeal
  let π := Ideal.Quotient.mk N
  have hnil (a : R) (ha : a ∈ N) : IsNilpotent a := isNilpotent_of_mem_primeRadical ha
  have hNJ : N ≤ Ring.jacobson R := fun a ha =>
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul (fun r => hnil _ (N.mul_mem_left r ha))
  have hs : P_11 (R ⧸ N) := MarkovMaxPICore.P_11_quotient_primeRadical
  obtain ⟨hl', hr'⟩ :=
    AnnihilatorNilpotentQuotient.both_of_quotient hl hr N
      (FisherNil.isNilpotent_of_acc_both hl hr N hnil) hs
  let : IsBezout (R ⧸ N) := IsBezout.of_surjective π Ideal.Quotient.mk_surjective
  have hGoldie := BezoutSemiprimeAnnihilators.goldie hs hl' hr'
  intro e he
  obtain ⟨p, hp, hep, hpI⟩ := BezoutCompressible.exists_central_of_goldie hs hGoldie (he.map π)
  have hpcomm := Semigroup.mem_center_iff.mp hp
  have hp_idem : IsIdempotentElem p := by
    change p * p = p
    have hfix : ∀ a ∈ Submodule.span (R ⧸ N) (Set.range (π e * ·)), a * p = a := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨b, rfl⟩ := ha
        rw [mul_assoc, hpcomm b, ← mul_assoc, hep]
      | zero => exact zero_mul p
      | add a b _ _ ha hb => rw [add_mul, ha, hb]
      | smul a b _ hb => rw [smul_eq_mul, mul_assoc, hb]
    exact hfix p hpI
  obtain ⟨d, hd, hdp⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π
    (fun x hx => hnil x (Ideal.Quotient.eq_zero_iff_mem.mp hx)) p
    (Ideal.Quotient.mk_surjective p) hp_idem
  have hcross₁ (x : R) : (1 - d) * x * d ∈ Ring.jacobson R := by
    apply hNJ
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π ((1 - d) * x * d) = 0
    rw [map_mul, map_mul, map_sub, map_one, hdp, sub_mul, one_mul, sub_mul,
      ← hpcomm (π x), mul_assoc, hp_idem.eq, sub_self]
  have hcross₂ := BezoutSemiperfect.mul_one_sub_eq_zero_of_dedekindFinite hd hcross₁
  have hcross₃ := BezoutSemiperfect.mul_one_sub_eq_zero_of_dedekindFinite hd.one_sub (fun x => by
    rw [sub_sub_cancel, hcross₂ x]; exact zero_mem _)
  have hcen : d ∈ Set.center R := by
    rw [Semigroup.mem_center_iff]
    intro x
    have hx₁ := hcross₂ x
    have hx₂ := hcross₃ x
    rw [mul_sub, mul_one, sub_eq_zero] at hx₁
    rw [sub_sub_cancel, sub_mul, one_mul, sub_mul, sub_eq_zero] at hx₂
    exact hx₂.trans hx₁.symm
  have hde : e * d = e := by
    have hzero : π (e * (1 - d)) = 0 := by
      rw [map_mul, map_sub, map_one, hdp, mul_sub, mul_one, hep, sub_self]
    have hn := hnil _ (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    have hcom : Commute e (1 - d) := by
      change e * (1 - d) = (1 - d) * e
      rw [mul_sub, sub_mul, one_mul, mul_one, Semigroup.mem_center_iff.mp hcen e]
    have hidem : IsIdempotentElem (e * (1 - d)) := by
      change e * (1 - d) * (e * (1 - d)) = e * (1 - d)
      calc
        _ = e * ((1 - d) * e) * (1 - d) := by noncomm_ring
        _ = e * (e * (1 - d)) * (1 - d) := by rw [← hcom.eq]
        _ = (e * e) * ((1 - d) * (1 - d)) := by noncomm_ring
        _ = e * (1 - d) := by rw [he.eq, hd.one_sub.eq]
    have h := hidem.eq_zero_of_isNilpotent hn
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  obtain ⟨s, a, ha⟩ := exists_sum_of_mem_span_range hpI
  choose a' ha' using fun i => Ideal.Quotient.mk_surjective (I := N) (a i)
  choose b' hb' using fun i : R ⧸ N => Ideal.Quotient.mk_surjective (I := N) i
  let w := ∑ i ∈ s, a' i * e * b' i
  have hw : w ∈ Submodule.span R (Set.range (e * ·)) := by
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b' i, rfl⟩)
  have hπw : π w = p := by
    dsimp [w]
    rw [map_sum, ← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, ha', hb']
  have hdw : d - w ∈ Ring.jacobson R := by
    apply hNJ
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (d - w) = 0
    rw [map_sub, hdp, hπw, sub_self]
  obtain ⟨u, hu⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hdw).exists_right_inv
  have hmul : d * (1 - (d - w)) = d * w := by
    rw [mul_sub, mul_one, mul_sub, hd.eq]; abel
  have hmem : d ∈ Submodule.span R (Set.range (e * ·)) := by
    have h : d = d * w * u := by rw [← hmul, mul_assoc, hu, mul_one]
    rw [h]
    exact mul_mem_span_range (Submodule.smul_mem _ _ hw) _
  exact cornerCenter_eq_centerCorner_of_mem_span he hcen hde hmem

end BezoutAnnihilatorCompressible

/-- Left Bézout and ACC on both left and right annihilators imply compressibility. -/
@[dart_ring_theorem]
theorem T_101999 : P_67.left R ∧ P_89.left R ∧ P_89.right R → P_144 R :=
  fun ⟨hb, hl, hr⟩ => BezoutAnnihilatorCompressible.p144 hb hl hr

/-- The opposite-ring form of T_101999. -/
theorem T_101999_right : P_67.right R ∧ P_89.right R ∧ P_89.left R → P_144 R :=
  fun ⟨hb, hr, hl⟩ =>
    (SymmetricRingProperty.symmetric_iff R P_144).mpr
      (T_101999 (R := Rᵐᵒᵖ) ⟨hb, hr, (RingProperty.left_iff_right_op R).mp hl⟩)

end DartLean
