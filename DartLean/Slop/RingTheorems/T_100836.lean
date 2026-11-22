module

public import DartLean.Slop.Distributive.BezoutSerial
public import DartLean.Slop.RingProperties.P_25.Meta
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100836` — a semiperfect left Bezout ring is left serial

**Citation** (`T_100836/CITE.yaml`): R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon
and Breach (1991), 56.3 (b) ⟹ (a): a semiperfect ring whose finitely generated left ideals are
cyclic is left homo-serial, i.e. `_R R` is a direct sum of homo-uniserial (in particular
uniserial) left ideals.

**Proof.**  Take a complete orthogonal family of local idempotents `e₁, …, eₙ` (semiperfect), so
`R = ⨁ R eᵢ`, each `R eᵢ` has simple top and `R/J` has finite length.  For a finitely generated
`P ≤ R e`, the left ideal `P ⊕ R(1-e)` is finitely generated, hence `= R t` (Bezout); a
Chinese-remainder length count in `R/J` shows `P = R p` with `R p / J p` simple or zero (Wisbauer's
`γ(K ⊕ Q) ≤ γ(R)` count).  For `a, b ∈ R e` write `R a + R b = R p`; one of the two summands maps
onto the simple top of `R p`, so by Nakayama it is all of `R p`.  Hence any two cyclic, and so any
two, submodules of `R e` are comparable (`BezoutSerial.chain_of_le_span`).

The mirror
is `T_100836_right`. -/

variable {R : Type u} [Ring R]

/-- **T_100836** (`LOG.yaml`, DaRT side codes `0:25 ∧ 2:67 ⟹ 2:77`): *semiperfect ∧ left Bezout ⟹
left serial*. -/
@[dart_ring_theorem]
theorem T_100836 : P_25 R ∧ P_67.left R → P_77.left R := by
  rintro ⟨h25, h67⟩
  have : IsBezout R := h67
  have horth : ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0 := by
    have hR := ContKasch.isSemiperfectRing_of_P_25 h25
    have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hR.1
    rintro ⟨f, hf, hf0⟩
    refine orthogonallyFinite_of_no_infinite_iSupIndep (R := R ⧸ Ring.jacobson R) ?_
      ⟨fun n => Ideal.Quotient.mk _ (f n), hf.map _, fun n h0 => hf0 n ?_⟩
    · rintro ⟨g, hg0, hg⟩
      exact Set.infinite_univ (α := ℕ)
        ((WellFoundedGT.finite_ne_bot_of_iSupIndep hg).subset fun n _ => hg0 n)
    · exact eq_zero_of_isIdempotentElem_of_mem_jacobson (hf.idem n)
        (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨n, e, hcomp, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent horth
  have hmax : ∀ i, (topKernel R (e i)).IsMaximal := fun i =>
    isMaximal_topKernel_of_isLocalIdempotent
      (isLocalIdempotent_of_isPrimitiveIdempotent (isSemipotentRing_of_p25 h25) (hprim i))
  exact PIRSerial.P_77_left_of_completeOrthogonalIdempotents hcomp fun i =>
    BezoutSerial.chain_of_le_span
      (PIRSerial.length_ne_top_of_completeOrthogonalIdempotents hcomp hmax) (hcomp.idem i) (hmax i)

/-- The mirror of `T_100836`: *semiperfect ∧ right Bezout ⟹ right serial*. -/
theorem T_100836_right : P_25 R ∧ P_67.right R → P_77.right R := fun ⟨h25, h67⟩ =>
  T_100836 (R := Rᵐᵒᵖ) ⟨P_25.symmetric h25, h67⟩

end DartLean
