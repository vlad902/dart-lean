module

public import DartLean.Slop.Distributive.PIRDistributive

@[expose] public section

universe u

namespace DartLean

/-! # `T_100829` — left PIR ∧ right distributive ⟹ right PIR

Domain factors are handled by `BeauregardPRI` (Beauregard 1988, mirrored).

**Source.**  No source states this rule.  Tuganbaev, *Semidistributive Modules and Rings* (1998), Thm 9.18(1) splits a right
distributive left Noetherian ring into Artinian right uniserial rings and right distributive left
Noetherian domains; whether the domains are right Noetherian is his Exercise 9.63(1), answered here
for left PIDs by T_100824.  This project's proof (`DartLean/Slop/Distributive/PIRDistributive.lean`) avoids 9.18:

1. `R` is NI.  Over the largest nilpotent ideal, `R` splits into finitely many primes `P`
   (Jategaonkar's prime split).  `R/P` is a prime left PIR with distributive right ideals; it is
   right uniform (the largest right ideal disjoint from `yR` is two-sided), so its left zero-divisors
   form an ideal `Z = (R/P) z`, and `z b = 0` gives `z (R/P) b = 0`, so `Z = 0`: `P` is completely
   prime.
2. `R ≅ ∏ Tᵢ` with `Tᵢ` carrying a nilpotent completely prime ideal `N`
   (`PIRNIDecomposition.exists_decomposition`).  If `N = 0`, `Tᵢ` is a domain and T_100824 applies.
3. If `N = T n ≠ 0`, Stephenson's criterion and `PIRNilDomain.mem_of_mul_mem` (for `a ∉ N`, right
   multiplication by `a` is injective on `N/N²`, and `N = N a`) give `s ∉ N ⟹ s n ∉ N²`; then
   every `a ∉ N` is invertible modulo `N`, so `T` is local with nilpotent maximal ideal `N`.
4. A local ring with distributive right ideals is right uniserial (Stephenson), and `x ∈ Nᵏ ∖ Nᵏ⁺¹`
   generates `Nᵏ` on the right, so every right ideal is principal.
-/

variable {R : Type u} [Ring R]

/-- **T_100829**: a left PIR whose right ideals form a distributive lattice is a right PIR. -/
@[dart_ring_theorem]
theorem T_100829 : P_66.left R ∧ P_104.right R → P_66.right R := fun ⟨h66, h104⟩ =>
  PIRDistributive.P_66_right_of_P_66_left_of_P_104_right h66 h104

/-- Mirror of **T_100829**: a right PIR whose left ideals form a distributive lattice is a left PIR. -/
theorem T_100829_left : P_66.right R ∧ P_104.left R → P_66.left R := by
  rintro ⟨h66, h104⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_100829 (R := Rᵐᵒᵖ) ⟨h66, (RingProperty.left_iff_right_op R).mp h104⟩)

end DartLean
