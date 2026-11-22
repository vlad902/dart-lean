module

public import DartLean.Slop.ChainConditions.BezoutACCPSemiNoetherian
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_176.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101265` — semiprime ∧ Goldie (L) ∧ Bezout (L) ∧ ACC principal (R) ⟹ semi-Noetherian (L)

DaRT sides: `P_86` (Goldie), `P_67` (Bezout) and the conclusion `P_176` (semi-Noetherian: every
nonzero left ideal has a maximal submodule) are on the **left**; `P_88` (ACC on principal ideals)
is on the **right**.

**Proof.**  No published source is known (P. M. Cohn, *Free Ideal Rings and Localization in
General Rings*, CUP 2006, Prop. 2.2.2 and Ex. 2.3.x are same-side Bezout + ACC₁ ⟹ principal;
P. M. Cohn, *Right principal Bezout domains*, J. London Math. Soc. (2) 35 (1987) 251–262,
Cor. 4.2 covers right principal Bezout domains only).  Full proof in
`BezoutACCP.exists_covBy_of_bezout_accp`.  Sketch: let `I` be the largest left ideal with no
maximal submodule (two-sided) and `E = l(I)`.  Semiprimeness makes `I ⊕ E` essential, so Goldie
gives a regular `c₀ + e₀ ∈ I ⊕ E`; then `l(c₀), r(c₀) ⊆ E`, and an element that is left regular
modulo `E` is right regular modulo `E` (`c₀ a + e₀` is regular in `R`).  ACC on principal right
ideals gives an atom `p` (`c₀ ∈ pR` maximal with `Rp + E ≠ R`); left Bezout makes `(Rp + E)/E` a
maximal submodule of `R/E`.  The largest submodule `𝓙` of `R/E` without maximal submodules lies
in it, so `𝓙 = 𝓙 p`; a right-maximal `c` (in the sense of `c₀ c R`) with `c̄ ∈ 𝓙` then satisfies
`c (1 - t p) ∈ E`, whence `1 ∈ Rp + E`, a contradiction.  Working with "regular modulo `E`" avoids passing
to the quotient ring `R / ann(I)`, so no transfer of Goldie conditions is needed.

The domain case (`domain ∧ Bezout (L) ∧ ACC principal (R) ⟹ semi-Noetherian (L)`) follows, since
a left Bezout domain is left Goldie.  The conclusion cannot be strengthened to left Noetherian
(the opposite of the Cohn–Schofield ring `R_101076`).
-/

variable {R : Type u} [Ring R]

/-- **T_101265** (DaRT sides): semiprime ∧ left Goldie ∧ ACC on principal right ideals ∧ left
Bezout ⟹ left semi-Noetherian. -/
@[dart_ring_theorem]
theorem T_101265 : P_11 R ∧ P_86.left R ∧ P_88.right R ∧ P_67.left R → P_176.left R := by
  rintro ⟨hsemi, ⟨hdim, hacc⟩, hacc88, hbez⟩
  have : IsBezout R := hbez
  have hns : IsLeftNonsingular R := Goldie.isLeftNonsingular_of_semiprime hsemi hacc
  exact BezoutACCP.P_176_left_of_forall_covBy fun N hN =>
    BezoutACCP.exists_covBy_of_bezout_accp hsemi hns hdim hacc88 N hN

/-- The mirror of `T_101265`: semiprime ∧ right Goldie ∧ ACC on principal left ideals ∧ right
Bezout ⟹ right semi-Noetherian. -/
theorem T_101265_mirror : P_11 R ∧ P_86.right R ∧ P_88.left R ∧ P_67.right R → P_176.right R :=
  fun ⟨h11, h86, h88, h67⟩ =>
    T_101265 (R := Rᵐᵒᵖ) ⟨P_11.symmetric h11, h86, RingProperty.right_op_of_left R h88, h67⟩

end DartLean
