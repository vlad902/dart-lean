module

public import DartLean.Slop.FPF.FPFSimpleInjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100622` — right FPF ∧ right P-injective ∧ left quasi-duo ⟹ right simple-injective

**Source.** This project's own proof; a search
of DaRT's publications found no statement of it.  Only *one-sided* FPF is used.

**Proof** (left-handed, `FPFSimpleInj.P_107_left_of_minInjective`).  Left P-injective ⟹ left
mininjective (`MinInjKasch.minInjective_of_P_95`).  For a minimal left ideal `Rk`, mininjectivity
makes `kR` minimal (Nicholson–Yousif 2.21(a), mirrored), so `r(k)` is a maximal right ideal,
two-sided by right quasi-duo.  `FPFSimpleInj.extends_of_minInjective`: realise
`f : T → Rk` as `t ↦ t ξ` in the pushout `U = R² / {(t, -f t)}` modulo a complement of `R`; left FPF writes
`1 = ∑ gᵢ(uᵢ)`; essentiality and mininjectivity give `k uᵢ = k eᵢ` inside `R`, so
`k = ∑ k eᵢ cᵢ` with `cᵢ = gᵢ(1)`; two-sidedness of `r(k)` gives some `k cᵢ ≠ 0`, hence
`k cᵢ d = k`, and then `f(t) = t · gᵢ(ξ) d`.
-/

variable {R : Type u} [Ring R]

open FPFSimpleInj MinInjKasch

/-- **T_100622, mirror** (side codes `2:79 ∧ 2:95 ∧ 3:96 ⟹ 2:107`): *left FPF ∧ left
P-injective ∧ right quasi-duo ⟹ left simple-injective.* -/
theorem T_100622_left : P_79.{u}.left R ∧ P_95.left R ∧ P_96.right R → P_107.left R :=
  fun ⟨h79, h95, h96⟩ =>
    P_107_left_of_minInjective h79 (minInjective_of_P_95 h95)
      (fun _ hk => twoSided_of_P_96_right (minInjective_of_P_95 h95) h96 hk)

/-- **T_100622** (matching `T_100622/LOG.yaml`, side codes `3:79 ∧ 3:95 ∧ 2:96 ⟹ 3:107`):
*right FPF ∧ right P-injective ∧ left quasi-duo ⟹ right simple-injective.* -/
@[dart_ring_theorem]
theorem T_100622 : P_79.{u}.right R ∧ P_95.right R ∧ P_96.left R → P_107.right R :=
  fun ⟨h79, h95, h96⟩ =>
    T_100622_left (R := Rᵐᵒᵖ) ⟨h79, h95, (RingProperty.left_iff_right_op R).mp h96⟩

end DartLean
