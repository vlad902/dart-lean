module

public import DartLean.Slop.Duo.LamDugasQuasiDuo
public import DartLean.Slop.RingProperties.P_33.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100473` — π-regular NI ⟹ quasi-duo (both sides) ∧ strongly π-regular

**Citation** (`T_100473/CITE.yaml`): Junchao Wei, *Almost Abelian rings*, Communications in
Mathematics 21 (2013), 15–30, Proposition 6 (π-regular ring whose nilpotents form a one-sided
ideal is quasi-duo).

Proof: `J(R)` is nil (`T_127`); every nilpotent `x` lies in `J(R)` because `y * x` is nilpotent
for all `y` (`TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul`; only this left-multiplicative
closure of the nilpotents is used, the right-multiplicative closure works equally).
Hence `R ⧸ J(R)` is reduced and π-regular, so strongly regular, hence duo, and quasi-duo lifts
from `R ⧸ J(R)`; the right side is the same argument on `Rᵐᵒᵖ`.

**Strengthening over the entry:** the conclusion also includes strongly π-regular (`P_45`,
Lam–Dugas Cor. 4.9(2)), and the left-handed core `P_96_left_of_nilLeftClosed_of_P_46` only
assumes the nilpotents are closed under left multiplication (Wei's "one-sided ideal" form). -/

variable {R : Type u} [Ring R]

namespace WeiNI

/-- **Wei, Prop. 6 (left half, left-closed form).** A π-regular ring whose nilpotents are closed
under left multiplication is left quasi-duo. -/
theorem P_96_left_of_nilLeftClosed_of_P_46 (h : ∀ a r : R, IsNilpotent a → IsNilpotent (r * a))
    (hpi : P_46 R) : P_96.left R := by
  have hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := (T_127 hpi).2
  have hred : IsReduced (R ⧸ Ring.jacobson R) := by
    refine ⟨fun z hz => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨n, hn⟩ := hz
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    obtain ⟨m, hm⟩ := hnil _ hn
    rw [← pow_mul] at hm
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y => h _ y ⟨_, hm⟩
  have hpiQ : P_46 (R ⧸ Ring.jacobson R) :=
    LDQD.P_46_of_surjective _ Ideal.Quotient.mk_surjective hpi
  have hsr : P_12 (R ⧸ Ring.jacobson R) :=
    ⟨LDQD.isVonNeumannRegular_of_isReduced_of_P_46 hpiQ, hred⟩
  exact LDQD.P_96_left_of_quotient_jacobson
    (P_96_left_of_P_84_left (T_170_duo_left_of_stronglyRegular hsr))

/-- A π-regular NI ring is left quasi-duo. -/
theorem P_96_left_of_P_33_of_P_46 (hni : P_33 R) (hpi : P_46 R) : P_96.left R :=
  P_96_left_of_nilLeftClosed_of_P_46 hni.2.1 hpi

end WeiNI

/-- **T_100473**: π-regular ∧ NI ⟹ quasi-duo on both sides ∧ strongly π-regular. -/
@[dart_ring_theorem]
theorem T_100473 (h : P_46 R ∧ P_33 R) : (P_96.left R ∧ P_96.right R) ∧ P_45 R := by
  have hl := WeiNI.P_96_left_of_P_33_of_P_46 h.2 h.1
  exact ⟨⟨hl, WeiNI.P_96_left_of_P_33_of_P_46 (R := Rᵐᵒᵖ) (P_33.symmetric h.2)
    (P_46.symmetric h.1)⟩, LDQD.P_45_of_P_96_left_of_P_46 hl h.1⟩

end DartLean
