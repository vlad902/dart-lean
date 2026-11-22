module

public import DartLean.Slop.Distributive.DistributiveACCPGoldie

@[expose] public section

universe u

namespace DartLean

/-! # `T_101236` — right distributive ∧ left ACCP ∧ right Goldie ⟹ symmetric

**Proof** (engine `DistribACCPGoldie.P_36_P_109_left`, written left-handed for `Rᵐᵒᵖ`).
A ring with distributive right ideals, ACC on principal left ideals and right Goldie is a finite
product of local rings with nil maximal ideal (right chain rings) and right distributive domains:

1. Right Goldie and right distributive give finitely many pairwise incomparable completely prime
   ideals with nilpotent intersection `N`, and every element outside their union is right regular
   (Tuganbaev 1998, 7.13, 9.1(1), 9.2; `DistributiveUniformDim.exists_cp_family`,
   `eq_zero_of_mul_good`).  They are exactly the minimal completely prime ideals and split the
   ring along central idempotents.
2. In each factor the image `Q` of its minimal completely prime ideal is nil and contains every
   left zero-divisor.  If `Q ≠ 0` and `t ∉ Q`, then `tQ = Q` (Tuganbaev 9.1(1)) gives
   `0 ≠ z = t x₁ = t² x₂ = ⋯` with `xₖ ∈ Q`; left ACCP stops the chain `C x₀ ⊆ C x₁ ⊆ ⋯`, so
   `(1 - c t) xₙ₊₁ = 0` and `1 - c t ∈ Q`: `t` is a unit.  So the factor is local with nil
   maximal ideal `Q`, or a domain.
3. A local right distributive ring with left ACCP is symmetric (`T_101153`); a domain is
   symmetric; symmetric passes to finite products.

The structure statement is Tuganbaev, *Semidistributive Modules and Rings* (Kluwer, 1998),
Prop. 9.20(1) plus the left-ACCP step 2 (which replaces the "prime radical finitely generated"
hypothesis of Tuganbaev 9.21).  The rule itself is uncited; the proof is this project's own.
-/

variable {R : Type u} [Ring R]

/-- **T_101236** (DaRT sides `3:104 ∧ 2:88 ∧ 3:86 ⟹ 0:36`): *a ring whose right ideals form a
distributive lattice, with ACC on principal left ideals, which is right Goldie, is symmetric.* -/
@[dart_ring_theorem]
theorem T_101236 : P_104.right R ∧ P_88.left R ∧ P_86.right R → P_36 R := fun ⟨hd, h88, h86⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_36).mpr
    (DistribACCPGoldie.P_36_P_109_left (B := Rᵐᵒᵖ) hd (RingProperty.right_op_of_left R h88)
      h86).1

/-- The mirror of **T_101236**: *left distributive ∧ right ACCP ∧ left Goldie ⟹ symmetric.* -/
theorem T_101236_mirror : P_104.left R ∧ P_88.right R ∧ P_86.left R → P_36 R :=
  fun ⟨hd, h88, h86⟩ => (DistribACCPGoldie.P_36_P_109_left hd h88 h86).1

end DartLean
