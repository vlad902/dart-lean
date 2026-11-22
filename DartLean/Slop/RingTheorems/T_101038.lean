module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.RingProperties.P_80.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101038` — a left quasi-continuous ring without IBN is left self-injective

**Proof** (`QCNonIBN.injective_of_P_109_of_not_ibn`).  Write `R = D ⊕ P` with `D` square free, `P`
quasi-injective and `D`, `P` orthogonal (Mohamed–Müller, *Continuous and Discrete Modules*,
2.35/2.37; `QCTypes.exists_decomp`).  If `D = 0`, `R = P` is quasi-injective, hence left
self-injective by Baer.  If `D ≠ 0`, let `E = E(D)`, `Q = End_R(E)` and `Δ` the endomorphisms with
essential kernel.  `Q ⧸ Δ` is von Neumann regular (Lam, *Lectures on Modules and Rings*, 13.1) and
reduced (square-freeness passes to `E`), so strongly regular, hence unit-regular, stably finite,
and IBN as it is nonzero.  `r ↦ [extension of x ↦ π_D(x r)]` is a ring homomorphism
`R → (Q ⧸ Δ)ᵐᵒᵖ`, because `x ↦ π_P(x r)` from `D` to `P` has essential kernel by orthogonality;
so `R` has IBN.

This replaces the informal route through `End(E(R)) ⧸ J` and Goodearl's type decomposition
(*Von Neumann Regular Rings* 10.21, 9.17, 10.16) by the square-free/quasi-injective split.  It is the
non-IBN analogue of Utumi's "continuous of order `n > 1` ⟹ self-injective" (Utumi 1965, Cor. 7.5);
no source stating this rule is known, so the
argument is this project's.
-/

variable {R : Type u} [Ring R]

/-- **T_101038** (side codes `2 ∧ ¬0 ⟹ 2`): *left quasi-continuous ∧ ¬IBN ⟹ left self-injective*. -/
@[dart_ring_theorem]
theorem T_101038 : P_109.left R ∧ ¬ P_44 R → P_80.left R := fun ⟨h, hibn⟩ =>
  QCNonIBN.injective_of_P_109_of_not_ibn h hibn

/-- Mirror of **T_101038** (side codes `3 ∧ ¬0 ⟹ 3`). -/
theorem T_101038_right : P_109.right R ∧ ¬ P_44 R → P_80.right R := fun ⟨h, hibn⟩ =>
  QCNonIBN.injective_of_P_109_of_not_ibn (R := Rᵐᵒᵖ) h
    fun h' => hibn (MulOpposite.invariantBasisNumber_iff.mp h')

end DartLean
