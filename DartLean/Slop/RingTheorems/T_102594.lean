module

public import DartLean.Slop.Distributive.CoherentChainSocle
public import DartLean.Slop.Divisibility.LeftPIRCoherent
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.NewMetaProperties.MP_100001
public import DartLean.Slop.RingProperties.P_104.Meta
public import DartLean.Slop.RingProperties.P_99.Meta
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.RingTheorems.T_100656
public import DartLean.Slop.RingTheorems.T_616
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

/-! # Semiperfect left distributive right coherent rings have finitely generated right socle

Distributivity makes the idempotents central, so the ring is a finite product of local rings, and a
local distributive ring is a chain ring on the same side. Coherence passes to the factors, and a
finite product of rings with finitely generated socle has finitely generated socle. The local case
is `CoherentChainSocle.fg_socle`: a local ring whose right ideals form a chain, and in which left
annihilators of elements are finitely presented, has finitely generated left socle.

No published source is known; the proof is this project's own. -/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- A left coherent right chain ring has finitely generated left socle. -/
theorem P_99_left_of_P_76_right_of_P_87_left [IsLocalRing R] (hchain : P_76.right R)
    (hcoh : P_87.left R) : P_99.left R := by
  refine CoherentChainSocle.fg_socle (fun a b => ?_) fun c => ?_
  · have key {a b : R} (h : Ideal.span {op b} ≤ Ideal.span {op a}) : a ∣ b := by
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      exact ⟨z.unop, congrArg unop hz.symm⟩
    exact (hchain (Ideal.span {op b}) (Ideal.span {op a})).imp key key
  · exact hcoh _ (PrimaryCoherent.fg_leftAnnihilator hcoh c)

/-- The working orientation, with right distributivity and left coherence. -/
theorem T_102594_mirror : P_25 R ∧ P_104.right R ∧ P_87.left R → P_99.left R := by
  rintro ⟨h25, hd, hcoh⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · change (Ring.socle R).FG
    rw [Subsingleton.elim (Ring.socle R) ⊥]
    exact Submodule.fg_bot
  obtain ⟨n, e, he, hlocal⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  have hcent (i : Fin n) : IsMulCentral (e i) :=
    Semigroup.mem_center_iff.mpr fun z =>
      congrArg unop (DistributiveHelpers.idem_comm hd (RingRelationMeta.idemOp (he.idem i)) (op z))
  have : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have hs := he.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact zero_ne_one hs
  let E := he.ringEquivOfIsMulCentral hcent
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_99
    (fun i => (he.idem i).Corner) E fun i => ?_
  obtain ⟨_, hloc⟩ := isLocalIdempotent_iff.mp (hlocal i)
  let : IsLocalRing (he.idem i).Corner := hloc
  have hdc : P_104.right (he.idem i).Corner :=
    P_104.well_defined (RingRelationMeta.cornerOp (he.idem i)).symm
      (MP_7_P_104 (RingRelationMeta.idemOp (he.idem i)) hd)
  exact P_99_left_of_P_76_right_of_P_87_left (T_616 ⟨hloc, hdc⟩)
    (LeftPIRCoherent.left_of_pi MP_100001_P_87
      (B := fun j : ULift.{u} (Fin n) => (he.idem j.down).Corner)
      (P_87.well_defined (E.trans (RingEquiv.piCongrLeft
        (fun j => (he.idem j).Corner) Equiv.ulift).symm) hcoh) ⟨i⟩)

/-- **T_102594**: a semiperfect left distributive right coherent ring has finitely generated right
socle. -/
@[dart_ring_theorem]
theorem T_102594 : P_25 R ∧ P_104.left R ∧ P_87.right R → P_99.right R := fun ⟨h25, hd, hcoh⟩ =>
  T_102594_mirror (R := Rᵐᵒᵖ) ⟨P_25.symmetric h25, RingProperty.right_op_of_left R hd, hcoh⟩

end DartLean
