module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.ChainConditions.BassTheoremP

/-! # Bass's Theorem P for principal left ideals

**Bass's Theorem P, (3) ⟹ (1)** for DCC on principal *left* ideals (H. Bass, *Finitistic
dimension and a homological generalization of semi-primary rings*, Trans. AMS 95 (1960),
466–488, Theorem P; Lam, *A First Course in Noncommutative Rings*, (23.20), (24.25)). The
right-ideal version is `IsDCCPrincipalRight.isLeftPerfectRing`; here DCC on
principal left ideals of `B` is turned into `IsDCCPrincipalRight Bᵐᵒᵖ`
(`isDCCPrincipalRight_op_of_wf`). The consequences are:

* `isSemisimpleRing_of_jacobson_eq_bot_of_wf`: semiprimitive + DCC on principal left ideals
  ⟹ semisimple;
* `P_97_right_of_wf`: DCC on principal left ideals ⟹ `J(B)` is right T-nilpotent;
* `P_24_of_wf_quotient`: DCC on principal left ideals of `B ⧸ J(B)` ⟹ semilocal.
-/

@[expose] public section

universe u

namespace DartLean

open MulOpposite

section Bass

variable {B : Type u} [Ring B]

/-- DCC on principal left ideals of `B` is DCC on principal right ideals of `Bᵐᵒᵖ`, in the
elementwise form `IsDCCPrincipalRight`. -/
theorem isDCCPrincipalRight_op_of_wf (hwf : WellFoundedLT {I : Ideal B // I.IsPrincipal}) :
    IsDCCPrincipalRight Bᵐᵒᵖ := by
  intro b hb
  let f : ℕ → {I : Ideal B // I.IsPrincipal} := fun n => ⟨Ideal.span {(b n).unop}, ⟨_, rfl⟩⟩
  have hf : Antitone f := by
    refine antitone_nat_of_succ_le fun n => ?_
    obtain ⟨r, hr⟩ := hb n
    change Ideal.span {(b (n + 1)).unop} ≤ Ideal.span {(b n).unop}
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton']
    exact ⟨r.unop, by rw [hr, unop_mul]⟩
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition hf
  refine ⟨n, fun m hm => ?_⟩
  have h : Ideal.span {(b n).unop} = Ideal.span {(b m).unop} := congrArg Subtype.val (hn m hm)
  have hmem : (b n).unop ∈ Ideal.span {(b m).unop} := h ▸ Ideal.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨op a, by rw [← op_unop (b n), ← ha, op_mul, op_unop]⟩

/-- **Bass**: a semiprimitive ring with DCC on principal left ideals is semisimple. -/
theorem isSemisimpleRing_of_jacobson_eq_bot_of_wf (hJ : Ring.jacobson B = ⊥)
    (hwf : WellFoundedLT {I : Ideal B // I.IsPrincipal}) : IsSemisimpleRing B := by
  have hss : IsSemisimpleRing (Bᵐᵒᵖ ⧸ Ring.jacobson Bᵐᵒᵖ) :=
    (isDCCPrincipalRight_op_of_wf hwf).isSemisimpleRing_quotient_jacobson
  have hbot : Ring.jacobson Bᵐᵒᵖ = ⊥ := P_6.symmetric (R := B) hJ
  have e : Bᵐᵒᵖ ⧸ Ring.jacobson Bᵐᵒᵖ ≃+* Bᵐᵒᵖ :=
    (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot Bᵐᵒᵖ)
  have : IsSemisimpleRing Bᵐᵒᵖ := e.isSemisimpleRing
  exact isSemisimpleRing_mulOpposite_iff.mp this

/-- **Bass**: DCC on principal left ideals makes `J(B)` right T-nilpotent: for every sequence
`u` in `J(B)` some `uₙ ⋯ u₁ u₀` vanishes. -/
theorem P_97_right_of_wf (hwf : WellFoundedLT {I : Ideal B // I.IsPrincipal}) : P_97.right B :=
  isLeftTNilpotent_iff_old.mp
    (isLeftTNilpotent_jacobson_of_isDCCPrincipalRight (isDCCPrincipalRight_op_of_wf hwf))

/-- **Bass**: DCC on principal left ideals of `B ⧸ J(B)` makes `B` semilocal. -/
theorem P_24_of_wf_quotient
    (hwf : WellFoundedLT {I : Ideal (B ⧸ Ring.jacobson B) // I.IsPrincipal}) : P_24 B := by
  have : IsSemisimpleRing (B ⧸ Ring.jacobson B) :=
    isSemisimpleRing_of_jacobson_eq_bot_of_wf (Ring.jacobson_quotient_jacobson B) hwf
  change IsArtinianRing (B ⧸ Ring.jacobson B)
  infer_instance

end Bass

end DartLean
