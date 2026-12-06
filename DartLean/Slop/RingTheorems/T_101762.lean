module

public import DartLean.Slop.ChainConditions.BezoutGoldiePrimeRadicalQuotient
public import DartLean.Slop.RingProperties.P_176.Meta
public import DartLean.Slop.RingTheorems.T_562
public import DartLean.Slop.ChainConditions.BezoutACCPSemiNoetherian
public import DartLean.Slop.ChainConditions.SemiprimeBezoutRightACCPSemiNoetherian
public import DartLean.Slop.ChainConditions.SemilocalBezoutACCPSemiNoetherian

@[expose] public section

/-! # Two-sided semi-Noetherianity from left Goldie, left Bézout and right ACCP

The finite-block decomposition reduces the problem to semiprime left
Goldie factors, where the two semiprime rules apply, and semiperfect factors,
which are left principal ideal rings and satisfy the right semi-Noetherian
rule for semilocal rings.

No published source for this full implication is known. The block
reduction uses Robson, *Rings in which finitely generated right ideals are
principal*, Proc. London Math. Soc. (3) 17 (1967), 617–628, Theorems 4.1
and 4.3, with sides interchanged.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101762 : P_86.left R ∧ P_67.left R ∧ P_88.right R →
    P_176.left R ∧ P_176.right R := by
  rintro ⟨hg, hb, hacc⟩
  obtain ⟨n, A, _, e, hA⟩ := BezoutGoldieNilKernel.exists_ringEquiv_pi_of_leftGoldie hb hacc hg
  by_cases hn : Nonempty (Fin n)
  · let : Nonempty (Fin n) := hn
    have hfac (i : Fin n) : P_176.left (A i) ∧ P_176.right (A i) := by
      obtain ⟨hb', hacc', hcases⟩ := hA i
      rcases hcases with ⟨h11, hg', _⟩ | h25
      · have : IsBezout (A i) := hb'
        have hns := Goldie.isLeftNonsingular_of_semiprime h11 hg'.2
        exact ⟨BezoutACCP.P_176_left_of_forall_covBy fun N hN =>
            BezoutACCP.exists_covBy_of_bezout_accp h11 hns hg'.1 hacc' N hN,
          BezoutACCP.P_176_left_of_forall_covBy (R := (A i)ᵐᵒᵖ) fun N hN =>
            SemiprimeBezoutACCPSemiNoetherian.exists_covBy h11 (Or.inl hg') hacc' N hN⟩
      · exact ⟨T_562 (T_49.mp (BezoutACCP.isPrincipalIdealRing_of_semiperfect h25 hb' hacc')).1,
          BezoutACCPSemiNoetherian.P_176_right hb' hacc' h25.1⟩
    have hprod : MP_5 P_176 := MP_5_of_MP_6 MP_6_P_176
    exact ⟨PIRNIDecomposition.left_of_ringEquiv_pi hprod A e fun i => (hfac i).1,
      PIRNIDecomposition.left_of_ringEquiv_pi hprod (fun i => (A i)ᵐᵒᵖ)
        ((RingEquiv.op e).trans (RingEquiv.piMulOpposite A)) fun i => (hfac i).2⟩
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have : Subsingleton R := e.injective.subsingleton
    exact ⟨T_562 (show IsNoetherianRing R from inferInstance),
      T_562 (R := Rᵐᵒᵖ) (show IsNoetherianRing Rᵐᵒᵖ from inferInstance)⟩

theorem T_101762_mirror :
    P_86.right R ∧ P_67.right R ∧ P_88.left R → P_176.right R ∧ P_176.left R := by
  rintro ⟨hg, hb, hacc⟩
  obtain ⟨hr, hl⟩ := T_101762 (R := Rᵐᵒᵖ) ⟨hg, hb, RingProperty.right_op_of_left R hacc⟩
  exact ⟨hr, (RingProperty.left_iff_right_op R).mpr hl⟩

end DartLean
