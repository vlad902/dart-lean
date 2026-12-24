module

public import DartLean.Slop.FPF.SqFreeIdealMcCoy
public import DartLean.Slop.Annihilators.SquareFreeMcCoy
public import DartLean.Slop.FPF.SqFreeIdeals

@[expose] public section

universe u

namespace DartLean

/-! # `T_102281` — NI ∧ left FPF ⟹ left McCoy

DaRT readable: "ring is NI ring AND ring is finitely pseudo-Frobenius on the left ===> ring is
McCoy on the left".

**Proof.** The only consequence of NI used is that every square-zero element lies in `J(R)`
(`SquareFreeMcCoy.mem_jacobson_of_P_33`); the core result `FPFSqFree.P_156_left_of_sqZero` is
stated under that weaker hypothesis (so it also covers left quasi-duo rings, via
`SquareFreeMcCoy.mem_jacobson_of_P_96_left`).

1. Over a left FPF ring every nonzero left ideal contains a nonzero square-free left ideal: the
   hull quotient `End(E(R))/{essential kernel}` has a full abelian idempotent
   (`FPFHullTrace.exists_full_abelianIdem`), whose lift `p` has `p E` square free
   (`FPFSqFree.exists_sqFree_le`).
2. With square-zero elements in `J(R)`, every nonzero two-sided ideal contains a nonzero
   two-sided ideal square free as a left module (`FPFSqFree.exists_sqFree_ideal`): trace elements
   of `R/D ⊕ R/I` are glued by FPF separators into one `c` with `R c ≅ R/D` square free and `c`
   outside a prime `P`; square-zero elements `y t c` (`c y = 0`) put `r(c)` in `P`, which forces
   `I ∩ core(R c) ≠ 0`.
3. A maximal independent family of such ideals has essential sum; `f g = 0` reduces to a
   polynomial with coefficients in one square-free ideal, where a degree argument produces a
   nonzero coefficient left-annihilating `g` (`FPFSqFree.P_156_left_of_sqFree_ideals`).

No published source is known; the proof is this project's own.
-/

variable {R : Type u} [Ring R]

/-- **Left FPF rings whose square-zero elements lie in `J(R)` are left McCoy.** -/
theorem FPFSqFree.P_156_left_of_sqZero (h79 : P_79.left R)
    (hJ : ∀ u : R, u * u = 0 → u ∈ Ring.jacobson R) : P_156.left R :=
  FPFSqFree.P_156_left_of_sqFree_ideals h79 fun _ hH hH0 =>
    FPFSqFree.exists_sqFree_ideal h79 hJ hH hH0

/-- **T_102281**: NI ∧ left FPF ⟹ left McCoy. -/
@[dart_ring_theorem]
theorem T_102281 : P_33 R ∧ P_79.{u}.left R → P_156.left R
  | ⟨h33, h79⟩ =>
    FPFSqFree.P_156_left_of_sqZero h79 (SquareFreeMcCoy.mem_jacobson_of_P_33 h33)

end DartLean
