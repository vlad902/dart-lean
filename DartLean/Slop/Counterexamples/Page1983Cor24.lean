module

public import DartLean.Slop.Rings.R_100365.Subsets
public import DartLean.Slop.Rings.R_100365.Properties

@[expose] public section

/-! # Page 1983 Cor 2.4 (= Faith–Page Cor 2.14) is false

S. S. Page, *Semiperfect FPF rings*, Proc. Amer. Math. Soc. 89 (1983) 395–401, **Corollary 2.4**
(= C. Faith, S. Page, *FPF Ring Theory*, LMS Lecture Note Series 88 (1984), Cor. 2.14): "If `R` is
right FPF semiperfect and `Q = Q^r_max(R)`, then `J(R) ⊇ J(Q) = Z_r(R) = Z_r(Q)`."

We refute the part `J(Q) = Z_r(R)`, in the weak form "every `r ∈ R` whose image lies in `J(Q)`
lies in `Z_r(R)`" (`not_page1983_cor24`). Refuting this weaker statement refutes the corollary.

**Counterexample**: Dubrovin's chain ring `T = R_100365 ⟨ℚ⟩`. It is local (so semiperfect), right
FPF and right Kasch, so `Qʳ_max(T) = T` (`R_100365.ofRing_surjective`). The element `x̄ = ē₋₁` lies
in `J(T)`, hence its image lies in `J(Q)` (`R_100365.ofRing_xbar_mem_jacobson`), but its right
annihilator is `0`, so `x̄ ∉ Z_r(T)` (`R_100365.xbar_notMem_rightSingularIdeal`).

`Qʳ_max` is `MaxRightQuotientRing` and `Z_r(R)` is the left singular ideal of `Rᵐᵒᵖ`
(`singularIdeal Rᵐᵒᵖ`). Semiperfect is `P_25`, right FPF is `P_79.right`.
-/

namespace DartLean

open MulOpposite

/-- **Page 1983 Cor 2.4 is false**: a semiperfect right FPF ring `R` can have an element `r`
whose image in `Q = Qʳ_max(R)` lies in `J(Q)` while `r ∉ Z_r(R)`. Witness: `R_100365 ⟨ℚ⟩`, `r = x̄`. -/
theorem not_page1983_cor24 :
    ¬ ∀ (R : Type) [Ring R], P_25 R → P_79.right R →
      ∀ r : R, MaxRightQuotientRing.ofRing r ∈ Ring.jacobson (MaxRightQuotientRing R) →
        op r ∈ singularIdeal Rᵐᵒᵖ := fun h =>
  R_100365.xbar_notMem_rightSingularIdeal
    (h (R_100365 ⟨ℚ⟩) (P_25_R_100365 ⟨ℚ⟩) (P_79_right_R_100365 ⟨ℚ⟩) _ R_100365.ofRing_xbar_mem_jacobson)

/-- **The consequence used in the `docs/errata.md` entry**: since a right Kasch ring is its own maximal
right quotient ring, Cor 2.4 would give `J(R) ⊆ Z_r(R)` for semiperfect right FPF right Kasch
rings. This is false too. -/
theorem not_page1983_cor24_kasch :
    ¬ ∀ (R : Type) [Ring R], P_25 R → P_79.right R → P_81.right R →
      ∀ r : R, r ∈ Ring.jacobson R → op r ∈ singularIdeal Rᵐᵒᵖ := fun h =>
  R_100365.xbar_notMem_rightSingularIdeal
    (h (R_100365 ⟨ℚ⟩) (P_25_R_100365 ⟨ℚ⟩) (P_79_right_R_100365 ⟨ℚ⟩) (P_81_right_R_100365 ⟨ℚ⟩) _
      R_100365.xbar_mem_jacobson)

end DartLean
