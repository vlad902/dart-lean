module

public import DartLean.Slop.FPF.FPFNoetherianOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_100547` — a Noetherian FPF ring is an Ore ring

**Citation** (`T_100547/CITE.yaml`): T. G. Faticoni, *FPF rings I: The Noetherian case*,
Comm. Algebra 13 (1985) 2119–2136, Theorem 1.6(a),(c) (`C(0) = C(N)` for a Goldie FPF ring),
with Small's theorem (McConnell–Robson 4.1.4; Chatters–Hajarnavis Theorem 2.3).

**Proof** (`FPFNoeth.P_94_left_right`).  Let `N` be the largest nilpotent ideal.
* `C(N) ⊆ C(0)` (`FPFNoeth.exists_regMod_reg`, Faticoni 1.2(a), 1.4(b), 1.5 mirrored): left FPF
  makes `N` left singular, `ℓ(N)` an essential left ideal and the `C(N)`-torsion of `ℓ(N)` zero,
  so `x c = 0` with `c ∈ C(N)` forces `x = 0`; the other side is the same for `Rᵐᵒᵖ`.
* Small's theorem (`PIROre.P_94_left_of_regMod`, reduced rank): for regular `s`,
  `ρ(R ⧸ R s) = 0`, so `R ⧸ R s` is `C(N)`-torsion, and `C(N) ⊆ C(0)` gives the Ore condition.
-/

variable {R : Type u} [Ring R]

/-- **T_100547** (side codes `1 ∧ 1 ⟹ 1`): *FPF (both sides) ∧ Noetherian (both sides) ⟹ Ore (both
sides)*. -/
@[dart_ring_theorem]
theorem T_100547 :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_64.left R ∧ P_64.right R) →
      P_94.left R ∧ P_94.right R :=
  fun ⟨⟨h79l, h79r⟩, h64l, h64r⟩ => FPFNoeth.P_94_left_right h79l h79r h64l h64r

end DartLean
