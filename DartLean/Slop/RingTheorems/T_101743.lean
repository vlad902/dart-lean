module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.CSContinuous.QuasiContinuousOrthogonalCorners
public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.CSContinuous.CSHalving
public import DartLean.Slop.RingTheorems.T_27
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_80.Def

@[expose] public section

universe u

namespace DartLean

/-! # Self-injectivity of directly irreducible semiprimitive quasi-continuous rings

The square-free/quasi-injective decomposition is Mohamed–Müller, *Continuous and Discrete
Modules* (1990), Theorem 2.37. The argument here uses pairs of graphs to show that complementary
orthogonal left ideals have vanishing mixed corners in a semiprimitive quasi-continuous ring.
Direct irreducibility then makes the quasi-injective component either zero or the whole ring.
In the first case, square-freeness forces all idempotents to be central.
-/

open QuasiContIC QCTypes

variable {R : Type u} [Ring R]

/-- Orthogonal complementary columns have central support in a semiprimitive QC ring. -/
theorem QuasiContIC.central_of_orth (hQC : IsQC R R) (hJ : P_6 R) {e : R}
    (he : IsIdempotentElem e) (horth : Orth (Ideal.span {e}) (Ideal.span {1 - e})) :
    e ∈ Set.center R := by
  apply mem_center_of_forall_peirce_eq_zero (T_27 hJ)
  intro x
  have hright := peirce_mem_jacobson_of_orth hQC he horth x
  change Ring.jacobson R = ⊥ at hJ
  simpa [hJ] using hright

/-- A directly irreducible, non-Abelian semiprimitive left quasi-continuous ring is left
self-injective. -/
@[dart_ring_theorem]
theorem T_101743 :
    P_6 R ∧ P_109.left R ∧ P_38 R ∧ ¬ P_40 R → P_80.left R := by
  rintro ⟨hJ, hqc, hdi, hnab⟩
  have hQC := isQC_of_P_109 hqc
  obtain ⟨D, P, hd⟩ := exists_decomp hQC
  obtain ⟨e, he, heD, heP⟩ := exists_isIdempotentElem_of_isCompl hd.compl
  have hc : ∀ e : R, IsIdempotentElem e → e ∈ Set.center R → e = 0 ∨ e = 1 :=
    fun e he hz => hdi e he (fun x => ((Semigroup.mem_center_iff.mp hz) x).symm)
  obtain h0 | h1 := hc e he (central_of_orth hQC hJ he (heD ▸ heP ▸ hd.orth))
  · exact QCNonIBN.injective_of_relInj_top (by rw [heP, h0, sub_zero, Ideal.span_singleton_one]) hd.qi
  · exfalso
    apply hnab
    intro v hv x
    have htop : D = ⊤ := by rw [heD, h1, Ideal.span_singleton_one]
    obtain hsq := hd.sqFree
    rw [htop] at hsq
    exact ((Semigroup.mem_center_iff.mp
      (central_of_orth hQC hJ hv (orth_span_of_squareFree_top hsq hv))) x).symm

/-- Right-handed form of the self-injectivity criterion. -/
theorem T_101743_right :
    P_6 R ∧ P_109.right R ∧ P_38 R ∧ ¬ P_40 R → P_80.right R := by
  rintro ⟨hJ, hqc, hdi, hnab⟩
  exact T_101743 (R := Rᵐᵒᵖ)
    ⟨P_6.symmetric hJ, hqc, P_38.symmetric hdi,
      fun h => hnab ((SymmetricRingProperty.symmetric_iff R P_40).mpr h)⟩

end DartLean
