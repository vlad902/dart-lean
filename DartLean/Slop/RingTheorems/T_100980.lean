module

public import DartLean.Slop.FPF.FPFKaschSemilocalHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100980` — left FPF ∧ right Kasch ⟹ semilocal

**Citation.**  None: this project's own proof.  The non-semilocal FPF examples in Faith–Page, *FPF Ring Theory*, LMS Lecture Notes 88 (1984)
(`ℤ`, infinite products of commutative self-injective rings) are not Kasch.

**Proof** (all steps in `DartLean/Slop/FPF/FPFKaschSemilocalHelpers.lean`; right modules are
`Rᵐᵒᵖ`-modules).
1. *Theorem Q* (`FPFKaschSemilocal.exists_finite_types`).  For a set `E` of simple right
   modules and `τ'` with a different annihilator, put `H_E` = the sum of all images of maps
   `τ → R_R`, `τ ∈ E`.  `H_E ∩ H_{τ'} = 0` (a simple submodule of both would be isomorphic to a
   member of `E` and to `τ'`), so `R ⧸ H_E ⊕ R ⧸ H_{τ'}` is faithful, hence a generator by left
   FPF; right Kasch gives `r(H_τ) ⊆ ann τ`, so `ann(E) + ann(τ') = R`.  Taking `E` = all types
   with annihilator `≠ ann τ` and a maximal-ideal argument, finitely many simple right modules
   `τ₁, …, τₙ` realize every annihilator of a simple right module.
2. *Lemma B* (`FPFKaschSemilocal.exists_finite_ann`).  For a simple right `τ ↪ R_R` with
   `D = End τ` and a `D`-hyperplane `U ∌ t₀`, the left ideal `L = Σ_{g : τ → R} g(U)` contains
   no nonzero right ideal (project a simple right submodule of `L` back to `τ` through the
   semisimple `Σ g(τ)`: the image would lie in `U`).  Left FPF makes `R ⧸ L` a generator, so
   `1 = Σ rᵢ xᵢ` with `L xᵢ = 0`; then `U xᵢ = 0`, `τ xᵢ = D (t₀ xᵢ)`, and the finitely many
   `t₀ xᵢ` cut out `ann τ`.
3. `R ⧸ J` embeds (as a right module) in a finite product of copies of the `τᵢ`, so it is
   Artinian; `P_24` is symmetric.

The opposite-side pairing matters only through which
modules FPF and Kasch talk about; the mirror `T_100980_right` is the same theorem for `Rᵐᵒᵖ`.
-/

variable {R : Type u} [Ring R]

/-- **T_100980** (side codes `2:79 ∧ 3:81 ⟹ 0:24`): *left FPF ∧ right Kasch ⟹ semilocal.* -/
@[dart_ring_theorem]
theorem T_100980 : P_79.{u}.left R ∧ P_81.right R → P_24 R := fun ⟨hfpf, hK⟩ =>
  P_24.well_defined (RingEquiv.opOp R).symm
    (P_24.symmetric (FPFKaschSemilocal.P_24_op hfpf hK))

/-- **T_100980, mirror** (side codes `3:79 ∧ 2:81 ⟹ 0:24`). -/
theorem T_100980_right : P_79.{u}.right R ∧ P_81.left R → P_24 R := fun ⟨hfpf, hK⟩ =>
  P_24.well_defined (RingEquiv.opOp R).symm
    (P_24.symmetric (T_100980 (R := Rᵐᵒᵖ) ⟨hfpf, P_81.well_defined (RingEquiv.opOp R) hK⟩))

end DartLean
