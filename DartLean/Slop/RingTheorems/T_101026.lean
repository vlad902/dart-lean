module

public import DartLean.Slop.RingTheorems.T_101026.SemiperfectFPFCS
public import DartLean.Slop.RingProperties.P_110.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_101026` — semiperfect ∧ right FPF ⟹ right CS

No citation: this project's own proof. Searched Faith–Page, *FPF Ring Theory* (LMS LN 88, 1984),
Page, *Semiperfect FPF rings* (Proc. AMS 89, 1983) and T. G. Faticoni, *Semi-perfect FPF rings and
applications* (J. Algebra 107, 1987) for the statement.

**Proof** (`SPFPFCS.isCSRing_of_P_25_of_P_79_left`, left-handed).  `1 = ∑ εᵢ` with local `εᵢ`,
each `R εᵢ` uniform (Faith–Page 2.1A).
1. *FPF cancellation*: a f.g. uniform module `N ⊇ R x ≅ R εᵢ` is `≅ R εᵢ`.  `N × R f`, with `f`
   the sum of the `εⱼ` with `R εⱼ ≇ R εᵢ`, is faithful, so `R εᵢ` splits off it, and it can only
   split off `N`.
2. A f.g. module with an essential submodule `⊕ R xₖ`, `R xₖ ≅ R ε_{σ k}`, is projective: peel off
   one summand at a time through a maximal complement and step 1.
3. For a left ideal `N₀` let `K` be a closure of it (maximal disjoint from a complement of `N₀`)
   and `S` maximal with `K ∩ R e_S = 0`.  Then `K ⊕ R e_S` is essential, `R ⧸ K` has the essential
   submodule `⊕_{j ∈ S} R ε̄ⱼ`, so it is projective (step 2) and `K` is a summand.
This avoids Faticoni's structure theory of `R / Z(R)`.
-/

variable {R : Type u} [Ring R]

/-- **T_101026, left-handed core**: a semiperfect left FPF ring is left CS. -/
theorem P_110_left_of_P_25_of_P_79_left (h25 : P_25 R) (h79 : P_79.{u}.left R) :
    P_110.left R :=
  P_110_of_isCSRing (SPFPFCS.isCSRing_of_P_25_of_P_79_left h25 h79)

/-- **T_101026** (`0:25 ∧ 3:79 ⟹ 3:110`): *semiperfect ∧ right FPF ⟹ right CS*. -/
@[dart_ring_theorem]
theorem T_101026 : P_25 R ∧ P_79.{u}.right R → P_110.right R := fun ⟨h25, h79⟩ =>
  P_110_left_of_P_25_of_P_79_left (R := Rᵐᵒᵖ) (P_25.symmetric h25) h79

/-- **T_101026, mirror** (`0:25 ∧ 2:79 ⟹ 2:110`): *semiperfect ∧ left FPF ⟹ left CS*. -/
theorem T_101026_left : P_25 R ∧ P_79.{u}.left R → P_110.left R := fun ⟨h25, h79⟩ =>
  P_110_left_of_P_25_of_P_79_left h25 h79

end DartLean
