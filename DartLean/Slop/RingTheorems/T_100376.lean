module

public import DartLean.Slop.FPF.FPFSemiprimeGoldie

@[expose] public section

universe u

namespace DartLean

/-! # `T_100376` — a semiprime, orthogonally finite, right FPF ring is Goldie on both sides

**Citation** (`T_100376/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge University Press (1984),
Theorem 3.4(1) (p. 3.5) and Corollary 3.16B (Page, p. 3.21).

**Proof.** `FPFGoldie.P_86_left_and_right_of_fpf` applied to `Rᵐᵒᵖ`; an orthogonally finite ring
has no infinite family of orthogonal nonzero central idempotents.  Instead of decomposing `R`
into prime factors, the proof shows directly that `Qˡ_max(Rᵐᵒᵖ)` is semisimple: an infinite
orthogonal family of nonzero idempotents in the corner `GQG` of its full abelian idempotent would
produce an infinite orthogonal family of nonzero central idempotents of `Rᵐᵒᵖ`.

**Statement vs. entry.** Generalized: the hypothesis "orthogonally finite" is weakened to "no
infinite set of orthogonal nonzero *central* idempotents" (`FPFGoldie.NoInfCentralOrth`, exactly
Faith–Page's 3.4(1) hypothesis), which is not a DaRT property.  The mirror (left FPF) is
`T_100376_mirror`. -/

variable {R : Type u} [Ring R]

/-- The generalized form: no infinite orthogonal family of nonzero central idempotents. -/
theorem T_100376_general (h79 : P_79.{u}.right R) (h11 : P_11 R)
    (hcf : FPFGoldie.NoInfCentralOrth Rᵐᵒᵖ) : P_86.left R ∧ P_86.right R := by
  have h11' : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_11).1 h11
  have hG := FPFGoldie.P_86_left_and_right_of_fpf h11' h79 hcf
  exact ⟨(RingProperty.left_iff_right_op R).2 hG.2, hG.1⟩

@[dart_ring_theorem]
theorem T_100376 :
    P_79.{u}.right R ∧ P_11 R ∧ P_39 R → P_86.left R ∧ P_86.right R :=
  fun ⟨h79, h11, h39⟩ => T_100376_general h79 h11 (FPFGoldie.noInfCentralOrth_of_P_39
    ((SymmetricRingProperty.symmetric_iff' R P_39).1 h39))

/-- The mirror of `T_100376` (left FPF). -/
theorem T_100376_mirror (h79 : P_79.{u}.left R) (h11 : P_11 R) (h39 : P_39 R) :
    P_86.left R ∧ P_86.right R :=
  FPFGoldie.P_86_left_and_right_of_fpf h11 h79 (FPFGoldie.noInfCentralOrth_of_P_39 h39)

end DartLean
