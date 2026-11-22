module

public import DartLean.Slop.FPF.FPFPInjectiveTop

@[expose] public section

universe u

namespace DartLean

/-! # `T_101070` — semilocal ∧ FPF ∧ P-injective ⟹ self-injective (right)

**Citation.** None: the proof is this project's own.

**Proof** (left-handed, `FPFPInjTop.injective_of_semilocal`).  Left P-injectivity gives
`J = Z(_R R)` (Nicholson–Yousif, *Quasi-Frobenius Rings*, Thm 5.14, mirrored).  By Baer's criterion
it suffices that every f.g. essential extension `j : R ↪ M` retracts, i.e. that the right ideal
`D = {θ (j 1) : θ : M → R}` satisfies `D + J = R`.  Embed `M` in the injective hull `E`, rotate it by
extensions `ρ_k` of right multiplication by lifts `r_k` of the matrix units of the
Wedderburn–Artin decomposition of `R ⧸ J`, and apply FPF to `M' = M + Σ ρ_k M`: `1 = Σ gᵢ(vᵢ)`.
With `dᵢ = gᵢ(1)`: every `r_k dᵢ ∈ D`, and `dᵢ c ∈ J = Z` for all `i` forces `c ∈ Z = J`.  In the
semisimple ring `R ⧸ J`, `D̄ = εS` and `u = 1 - ε` kills every `e_ab d̄ᵢ`, hence `u S d̄ᵢ = 0`;
semiprimeness gives `d̄ᵢ u = 0`, so `u = 0` and `D̄ = S`. -/

variable {R : Type u} [Ring R]

/-- **T_101070, mirror** (`0:24 ∧ 2:79 ∧ 2:95 ⟹ 2:80`): *semilocal ∧ left FPF ∧ left P-injective ⟹
left self-injective.* -/
theorem T_101070_left : P_24 R ∧ P_79.{u}.left R ∧ P_95.left R → P_80.left R :=
  fun ⟨h24, h79, h95⟩ => FPFPInjTop.injective_of_semilocal h24 h79 h95

/-- **T_101070** (matching `T_101070/LOG.yaml`, `0:24 ∧ 3:79 ∧ 3:95 ⟹ 3:80`): *semilocal ∧ right FPF
∧ right P-injective ⟹ right self-injective.* -/
@[dart_ring_theorem]
theorem T_101070 : P_24 R ∧ P_79.{u}.right R ∧ P_95.right R → P_80.right R :=
  fun ⟨h24, h79, h95⟩ => T_101070_left (R := Rᵐᵒᵖ) ⟨P_24.symmetric h24, h79, h95⟩

end DartLean
