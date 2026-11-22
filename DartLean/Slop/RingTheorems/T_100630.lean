module

public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.RingProperties.P_80.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100630` — FPF ∧ finite uniform dimension ∧ co-Hopfian ⟹ self-injective (right)

**Citation** (`T_100630/CITE.yaml`): T. G. Faticoni, *Localization in finite dimensional FPF
rings*, Pacific J. Math. 134 (1988) 79–99, Theorem 2.6: over a right FPF ring of finite right
uniform dimension, every f.g. submodule of the injective hull `E(R_R)` embeds in `R`.  The rule
is Theorem Ψ, a three-line consequence.

**Proof** (left-handed, `FPFDeltaStar.injective_of_P_83`).  By Baer's criterion it suffices that
every f.g. essential extension `j : R ↪ M` retracts (`FPFDeltaStar.injective_of_forall_retraction`;
the pushout of a map from a left ideal, modulo a complement of `R`, replaces `E(R)`).  Faticoni's
theorem (`FPFDeltaStar.faticoni`, proved here via the generalized Theorem Δ\*) embeds
`θ : M ↪ R`; then `θ (j r) = r x` with `x = θ (j 1)` of zero left annihilator, so `x` is a unit
by co-Hopficity and `θ · x⁻¹` is the retraction.
-/

variable {R : Type u} [Ring R]

/-- **T_100630, mirror** (`2:79 ∧ 2:85 ∧ 2:83 ⟹ 2:80`): *left FPF ∧ finite left uniform dimension ∧
left co-Hopfian ⟹ left self-injective.* -/
theorem T_100630_left : P_79.{u}.left R ∧ P_85.left R ∧ P_83.left R → P_80.left R :=
  fun ⟨h79, h85, h83⟩ => FPFDeltaStar.injective_of_P_83 h79 h85 h83

/-- **T_100630** (matching `T_100630/LOG.yaml`, `3:79 ∧ 3:85 ∧ 3:83 ⟹ 3:80`): *right FPF ∧ finite
right uniform dimension ∧ right co-Hopfian ⟹ right self-injective.* -/
@[dart_ring_theorem]
theorem T_100630 : P_79.{u}.right R ∧ P_85.right R ∧ P_83.right R → P_80.right R :=
  T_100630_left (R := Rᵐᵒᵖ)

end DartLean
