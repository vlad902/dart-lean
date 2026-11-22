module

public import DartLean.Slop.FPF.DuoBezoutFPF
public import DartLean.Slop.RingProperties.P_154.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100776` — uniserial domain (L) ∧ duo (R) ⟹ FPF (L)

**Proof.**  Let `R` be a domain whose left ideals form a chain and which is right duo
(`R x ⊆ x R`).
1. Left chain ⟹ left Bezout and left Ore; right duo ⟹ right Ore (`r s ∈ R s ⊆ s R`).
2. *Left bounded* (`DuoBezoutFPF.bdd_of_chain_rightDuo`): for `a ≠ 0` the right ideal `a² R` is a
   left ideal (right duo), hence comparable with `R a`.  If `R a ⊆ a² R` then `a = a² y`, so
   `a y = 1 = y a` and `R a = R`.  Either way `a² R ⊆ R a`.
3. A left bounded, left Bezout, two-sided Ore domain is left FPF
   (`DuoBezoutFPF.P_79_left_of_bounded`; the left-handed "if" half of Faith–Page, *FPF Ring
   Theory*, Theorem 4.7).

Step 2 is this project's own argument (Faith–Page 4.7 needs boundedness as a hypothesis), so the
citation list is empty; a search of DaRT's publications and the held FPF literature found no
statement of this row. -/

variable {R : Type u} [Ring R]

/-- **T_100776** (`2:154 ∧ 3:84 ⟹ 2:79`): *left uniserial domain ∧ right duo ⟹ left FPF.* -/
@[dart_ring_theorem]
theorem T_100776 : P_154.left R ∧ P_84.right R → P_79.left R := by
  rintro ⟨⟨hdom, hC⟩, h84⟩
  have hD := DuoBezoutFPF.rightDuo_elem h84
  let := ChainDomainFPF.oreSet (DuoBezoutFPF.leftChain_elem hC)
  have := DuoBezoutFPF.isBezout_of_chain hC
  exact DuoBezoutFPF.P_79_left_of_bounded
    (fun r s hs => by obtain ⟨c, hc⟩ := hD s r; exact ⟨s, c, hs, hc⟩)
    (DuoBezoutFPF.bdd_of_chain_rightDuo hC hD)

/-- Mirror of **T_100776** (`3:154 ∧ 2:84 ⟹ 3:79`): *right uniserial domain ∧ left duo ⟹ right
FPF.* -/
theorem T_100776_right : P_154.right R ∧ P_84.left R → P_79.right R := fun ⟨h154, h84⟩ =>
  T_100776 (R := Rᵐᵒᵖ) ⟨h154, RingProperty.right_op_of_left R h84⟩

end DartLean
