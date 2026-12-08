module

public import DartLean.Slop.FPF.ChainTwoPrimal
public import DartLean.Slop.FPF.OppositeChain
public import DartLean.Slop.RingTheorems.T_101594
public import DartLean.Slop.RingTheorems.T_616
public import DartLean.Slop.RingTheorems.T_74
public import DartLean.Slop.RingTheorems.T_97
public import DartLean.Slop.RingProperties.P_155.Meta
public import DartLean.Slop.RingProperties.P_34.Meta
public import DartLean.Slop.Annihilators.ArmendarizAbelian
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

/-! # Semiperfect Armendariz FPF rings are distributive and 2-primal

The local idempotents in a semiperfect decomposition are central by the Armendariz hypothesis.
Their corners inherit left FPF and Armendariz, so each corner is a chain ring on both sides and is 2-primal. The finite product preserves distributivity on both
sides and 2-primality. The converse follows from either distributivity property by `T_100403`.
A search found no published source for this equivalence.
-/

namespace DartLean

universe u

private theorem distributive_pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Ring (A i)]
    (h : ∀ i, P_104.left (A i)) : P_104.left (∀ i, A i) := by
  intro I J K
  let E := PiIdeal.piIdealOrderIso (R := A)
  apply E.injective
  simp only [map_inf, map_sup]
  exact funext fun i => h i (E I i) (E J i) (E K i)

variable {R : Type u} [Ring R]

/-- The semiperfect Armendariz left FPF rings are precisely the semiperfect left FPF rings
that are 2-primal and distributive on both sides. -/
@[dart_ring_theorem]
theorem T_101595 [Nontrivial R] :
    (P_25 R ∧ P_79.left R ∧ P_155 R) ↔
      (P_25 R ∧ P_79.left R ∧ P_34 R ∧ P_104.left R ∧ P_104.right R) := by
  constructor
  · rintro ⟨h25, hf, ha⟩
    obtain ⟨n, e, he, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
    let C (i : Fin n) := (he.idem i).Corner
    have hcent (i : Fin n) : IsMulCentral (e i) :=
      Semigroup.mem_center_iff.mpr fun r => (P155.commute_of_P_155 ha (he.idem i) r).symm
    let E := he.ringEquivOfIsMulCentral hcent
    have : Nonempty (Fin n) := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      have hs := he.complete
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
      exact zero_ne_one hs
    have hC (i : Fin n) : P_34 (C i) ∧ P_104.left (C i) ∧ P_104.right (C i) := by
      have hlocal : IsLocalRing (C i) := (isLocalIdempotent_iff.mp (hloc i)).2
      have : Nontrivial (C i) := hlocal.toNontrivial
      have hfC : P_79.left (C i) := FPFNoetherianSemiprime.P_79_left_corner (he.idem i) (hcent i) hf
      have haC := MP_7_P_155 (he.idem i) ha
      have hr := T_616 ⟨hlocal, ArmendarizFPF.right_distributive haC hfC (T_97 hlocal).2⟩
      have hl := SerialOppositeFPF.leftChain_of_rightChain hr hfC
      exact ⟨ChainFPF.twoPrimal hr hfC, T_74 hl, T_74 hr⟩
    exact ⟨h25, hf, PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_34 C E fun i => (hC i).1,
      P_104.well_defined E.symm (distributive_pi fun i => (hC i).2.1),
      P_104.well_defined ((RingEquiv.op E).trans (RingEquiv.piMulOpposite C)).symm
        (distributive_pi fun i => (hC i).2.2)⟩
  · rintro ⟨h25, hf, _, hl, _⟩
    exact ⟨h25, hf, T_100403 (Or.inl hl)⟩

/-- The opposite-ring form of `T_101595`. -/
theorem T_101595_right [Nontrivial R] :
    (P_25 R ∧ P_79.right R ∧ P_155 R) ↔
      (P_25 R ∧ P_79.right R ∧ P_34 R ∧ P_104.right R ∧ P_104.left R) := by
  have h25 : P_25 R ↔ P_25 Rᵐᵒᵖ := SymmetricRingProperty.symmetric_iff R P_25
  have h155 : P_155 R ↔ P_155 Rᵐᵒᵖ := SymmetricRingProperty.symmetric_iff R P_155
  have h34 : P_34 R ↔ P_34 Rᵐᵒᵖ := SymmetricRingProperty.symmetric_iff R P_34
  rw [RingProperty.right_iff_left_op R, h25, h155, h34, RingProperty.right_iff_left_op R,
    RingProperty.left_iff_right_op R]
  exact T_101595

end DartLean
