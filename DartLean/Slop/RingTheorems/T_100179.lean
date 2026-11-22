module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_160.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.CommutativeAlgebra.NormalConnectedDomain
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingTheorems.T_326
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

universe u

namespace DartLean

/-! # `T_100179` — DVR ⟺ one-dimensional Noetherian normal local ring

**Source of the entry** (`T_100179_iff`, not a row): H. Matsumura, *Commutative Ring Theory*,
Cambridge (1986), Theorem 11.2, p. 79: *a one-dimensional Noetherian local domain is a DVR iff it is
normal*.  The row (`T_100179/LOG.yaml`) cites (`CITE_2.yaml`) Matsumura §9, text after Theorem 9.1,
p. 64 / Stacks 030C (a Noetherian normal ring is a finite product of normal domains), in its
connected form.

**Proof.**
* `→`: a DVR is a Noetherian (PID) local integrally closed domain of dimension `1`
  (`IsDiscreteValuationRing.ringKrullDim_eq_one`); integrally closed domains are normal (`T_326`).
* `←`: a local ring has only trivial idempotents, so `R` is a domain by
  `isDomain_of_forall_isDomain_localization_of_connected` (`DartLean/Slop/CommutativeAlgebra/NormalConnectedDomain.lean`);
  then `R` is a normal domain (`T_326`), its nonzero primes are maximal (dimension `1`), it is not a
  field, and Mathlib's `IsDiscreteValuationRing.TFAE` concludes.

**Generalization (the tagged `T_100179`, `LOG.yaml`):** *normal ∧ Noetherian (both sides) ∧ directly
irreducible ⟹ domain* (DaRT assumes nontrivial rings, so `Nontrivial R` is
added).  Together with `T_326` this makes the hard direction of `T_100179_iff` essentially a corollary.

**Statement vs entry:** `T_100179_iff` is the entry (full iff); the row is the generalization. -/

variable {R : Type u} [Ring R]

/-- In a local commutative ring every idempotent is `0` or `1`. -/
theorem eq_zero_or_one_of_isIdempotentElem_of_isLocalRing {A : Type*} [CommRing A] [IsLocalRing A]
    {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel e 1) with hu | hu
  · right
    have : 1 - e = 0 := (hu.mul_right_eq_zero).mp h0
    exact (sub_eq_zero.mp this).symm
  · left
    exact (hu.mul_left_eq_zero).mp h0

/-- **T_100179 generalization** (`T_100179/LOG.yaml`, DaRT codes `0, 1, 0 ⟹ 0`): *a nontrivial
normal Noetherian directly irreducible ring is a domain.* -/
@[dart_ring_theorem]
theorem T_100179 [Nontrivial R] : P_118 R ∧ P_64.left R ∧ P_64.right R ∧ P_38 R → P_8 R := by
  rintro ⟨h118, hnoeth, -, h38⟩
  dsimp only [P_118, P_64, P_38, P_8, SymmetricRingProperty.coe_apply, RingProperty.left] at *
  obtain ⟨hcomm, hloc⟩ := h118
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact isDomain_of_forall_isDomain_localization_of_connected (fun p _ => (hloc p).1)
    fun e he => h38 e he fun x => mul_comm e x

/-- **The entry of T_100179** (DaRT `variety: 1`, side codes `0 ⟺ 0, 1, 0, 0`): *discrete valuation ring ⟺ normal
∧ Noetherian (both sides) ∧ local ∧ Krull dimension (classical) `= 1`*. -/
theorem T_100179_iff : P_160 R ↔
    P_118 R ∧ P_64.left R ∧ P_64.right R ∧ P_23 R ∧ ringClassicalKrullDim R = 1 := by
  constructor
  · intro h160
    obtain ⟨hcomm, hdom, hdvr⟩ := id h160
    let _ : CommRing R := IsMulCommutative.instCommRing
    have h127 : P_127 R := ⟨hcomm, hdom, inferInstance⟩
    have h118 : P_118 R := (T_326.mp h127).2
    have hl : P_64.left R := (inferInstance : IsNoetherianRing R)
    refine ⟨h118, hl, RingProperty.right_of_isMulCommutative hcomm hl,
      (inferInstance : IsLocalRing R), ?_⟩
    rw [ringClassicalKrullDim_eq_ringKrullDim]
    exact IsDiscreteValuationRing.ringKrullDim_eq_one R
  · rintro ⟨h118, hnoeth, hnoethr, hlocal, hdim⟩
    have hcomm : IsMulCommutative R := h118.1
    let _ : CommRing R := IsMulCommutative.instCommRing
    have : IsLocalRing R := hlocal
    have : IsNoetherianRing R := hnoeth
    have hdom : IsDomain R := by
      have h8 := T_100179 (R := R) ⟨h118, hnoeth, hnoethr, fun e he _ =>
        eq_zero_or_one_of_isIdempotentElem_of_isLocalRing he⟩
      exact h8
    have h127 : P_127 R := T_326.mpr ⟨hdom, h118⟩
    have hic : IsIntegrallyClosed R := h127.2.2
    rw [ringClassicalKrullDim_eq_ringKrullDim] at hdim
    have hnf : ¬ IsField R := fun hF => by
      rw [ringKrullDim_eq_zero_of_isField hF] at hdim
      exact absurd hdim (by decide)
    have hmax := (Ring.krullDimLE_one_iff_of_noZeroDivisors (R := R)).mp
      (Ring.krullDimLE_iff.mpr (by rw [hdim]; rfl))
    have hdvr : IsDiscreteValuationRing R := by
      have htfae := (IsDiscreteValuationRing.TFAE R hnf).out 1 4
      refine htfae.mpr ⟨hic, ?_⟩
      refine ⟨IsLocalRing.maximalIdeal R, ⟨?_, inferInstance⟩, fun P hP => ?_⟩
      · exact fun h => hnf ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr h)
      · exact IsLocalRing.eq_maximalIdeal (hmax P hP.1 hP.2)
    exact ⟨hcomm, hdom, hdvr⟩

end DartLean
