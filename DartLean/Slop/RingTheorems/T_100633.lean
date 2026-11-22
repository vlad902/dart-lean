module

public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.RingProperties.P_80.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100633` — FPF ∧ finite uniform dimension ∧ P-injective ⟹ self-injective (right)

**Strengthened.**  A weaker form concludes only
*simple-injective* (`3:107`); the same embedding gives full *self-injectivity* (`3:80`), which
implies it.

**Citation** (`T_100633/CITE.yaml`): T. G. Faticoni, *Localization in finite dimensional FPF
rings*, Pacific J. Math. 134 (1988) 79–99, Theorem 2.6 (f.g. submodules of `E(R_R)` embed in `R`
for right FPF `R` of finite right uniform dimension), plus a few lines.

**Proof** (left-handed, `FPFDeltaStar.injective_of_P_95`).  As in `T_100630`: for an f.g.
essential extension `j : R ↪ M`, Faticoni's theorem gives `θ : M ↪ R` with `θ (j r) = r x`, and
`x` has zero left annihilator.  Left P-injectivity at `R x` (the map `a x ↦ a`) gives `d` with
`x d = 1` (`P_95_iff`), so `θ · d` already retracts `j`; no unit is needed.  By Baer's criterion
(`FPFDeltaStar.injective_of_forall_retraction`) `R` is left self-injective.
-/

variable {R : Type u} [Ring R]

/-- **T_100633, mirror** (`2:79 ∧ 2:85 ∧ 2:95 ⟹ 2:80`): *left FPF ∧ finite left uniform dimension ∧
left P-injective ⟹ left self-injective.* -/
theorem T_100633_left : P_79.{u}.left R ∧ P_85.left R ∧ P_95.left R → P_80.left R :=
  fun ⟨h79, h85, h95⟩ => FPFDeltaStar.injective_of_P_95 h79 h85 h95

/-- **T_100633** (matching `T_100633/LOG.yaml`, `3:79 ∧ 3:85 ∧ 3:95 ⟹ 3:80`): *right FPF ∧ finite
right uniform dimension ∧ right P-injective ⟹ right self-injective.* -/
@[dart_ring_theorem]
theorem T_100633 : P_79.{u}.right R ∧ P_85.right R ∧ P_95.right R → P_80.right R :=
  T_100633_left (R := Rᵐᵒᵖ)

end DartLean
