module

public import DartLean.Slop.Annihilators.LocallyDomainRickartHelpers
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100658` — normal ∧ left coherent ⟹ left Rickart

`normal` (`P_118`) is commutative-only, so `commutative` is listed.

**Proof** (`LocallyDomainRickart.P_72_left_of_finitePresentation`).  Elementary and uncited.
1. For `a ∈ R`, `ann a` is the kernel of `R ↠ R a`, and `R a` is finitely presented (coherence),
   so `ann a` is finitely generated.
2. Each `R_𝔪` is a domain, so `a b = 0` forces `ann a + ann b = R` (both lie in no maximal
   ideal); hence every `b ∈ ann a` has `b = b c` with `c ∈ ann a`.
3. For generators `b₁, …, bₙ` of `ann a` with `bᵢ = bᵢ cᵢ`, `e = 1 - ∏ (1 - cᵢ) ∈ ann a` has
   `b e = b` on all of `ann a`, so `e` is idempotent and `ann a = R e` is a summand.

Only "every `R_𝔪` is a domain" is used from `normal`, and only "principal ideals are finitely
presented" from coherence.
-/

variable {R : Type u} [Ring R]

/-- **T_100658** (matching `T_100658/LOG.yaml`, side codes `0:1 ∧ 0:118 ∧ 2:87 ⟹ 2:72`):
*commutative ∧ normal ∧ left coherent ⟹ left Rickart.* -/
@[dart_ring_theorem]
theorem T_100658 : P_1 R ∧ P_118 R ∧ P_87.left R → P_72.left R := by
  rintro ⟨-, ⟨hc, h118⟩, h87⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine LocallyDomainRickart.P_72_left_of_finitePresentation (fun m _ => (h118 m).1)
    (fun a => h87 _ ⟨{a}, by simp⟩)

/-- **T_100658, mirror** (side codes `0:1 ∧ 0:118 ∧ 3:87 ⟹ 3:72`). -/
theorem T_100658_right : P_1 R ∧ P_118 R ∧ P_87.right R → P_72.right R := by
  rintro ⟨h1, h118, h87⟩
  exact T_100658 (R := Rᵐᵒᵖ) ⟨P_1.symmetric h1, P_118.symmetric h118, h87⟩

end DartLean
