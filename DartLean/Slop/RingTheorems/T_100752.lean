module

public import DartLean.Slop.FPF.FPFSameSideOre
public import DartLean.Slop.RingTheorems.T_100737

@[expose] public section

universe u

namespace DartLean

/-! # `T_100752` — a semiprime right coherent right FPF ring is Ore on both sides

The proposed row concluded right Ore only; left Ore is free from `T_100737`, so the
conclusion is Ore on both sides.

**Source.**  This project's proof (no printed source found; searched DaRT's publications and the
held FPF literature: Burgess 1984, Faith–Page 1984, Herbera–Menal 1989, Faticoni 1988).  It
generalizes T_100740 (right semihereditary ⟹ right coherent).

**Proof** (`DartLean/Slop/FPF/FPFSameSideOre.lean`, left-handed: `B` left FPF, `Q = Qˡ_max(B)`):
* Burgess 1984, Thm 1.3 (`FPFSemiprimeOre.exists_isRightDenom_mul_eq_one`): `q t = c` with
  `t ∈ B` a unit of `Q` (`Q` is Dedekind-finite, `FPFRegular.isDedekindFiniteMonoid`);
* `FPFSameSideOre.hasLeftDenoms_of_P_87_left`: right multiplication by `t` identifies the
  syzygies of `(1, q)` with those of `(t, c)`; the left ideal `B t + B c` is finitely presented
  (left coherent), so they are finitely generated, and their second coordinates generate the
  dense denominator ideal `{d | d q ∈ B}`, whence `∑ wᵢ dᵢ = 1` in the regular ring `Q`
  (`HasLeftDenoms`);
* `FPFSameSideOre.P_94_left_of_hasLeftDenoms` (`HasLeftDenoms` ⟹ left Ore).
-/

variable {R : Type u} [Ring R]

/-- **T_100752**: right FPF ∧ semiprime ∧ right coherent ⟹ Ore on both sides. -/
@[dart_ring_theorem]
theorem T_100752 : P_79.{u}.right R ∧ P_11 R ∧ P_87.right R → P_94.left R ∧ P_94.right R :=
  fun ⟨h79, h11, h87⟩ =>
    ⟨T_100737 ⟨h79, h11⟩, FPFSameSideOre.P_94_left_of_P_87_left (B := Rᵐᵒᵖ)
      ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11) h79 h87⟩

/-- Mirror of **T_100752**: left FPF ∧ semiprime ∧ left coherent ⟹ Ore on both sides. -/
theorem T_100752_left : P_79.{u}.left R ∧ P_11 R ∧ P_87.left R → P_94.left R ∧ P_94.right R :=
  fun ⟨h79, h11, h87⟩ =>
    ⟨FPFSameSideOre.P_94_left_of_P_87_left h11 h79 h87, T_100737_right ⟨h79, h11⟩⟩

end DartLean
