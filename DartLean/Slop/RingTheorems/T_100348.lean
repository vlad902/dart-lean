module

public import DartLean.Slop.Injectivity.PInjectiveC2
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

universe u

namespace DartLean

/-! # `T_100348` — a principally injective CS ring is continuous

**Citation** (`T_100348/CITE.yaml`): M. F. Yousif, *On continuous rings*, J. Algebra 191 (1997),
495–509, Proposition 1.21(ii), proof of (b) ⟹ (c): a right p-injective ring satisfies right C2
(W. K. Nicholson and M. F. Yousif, *Principally injective rings*, J. Algebra 174 (1995), 77–93,
Theorem 1.2), so with right CS it is right continuous.

**Strength relative to the source.**  Yousif assumes `(R ⊕ R)_R` CS; the proof only uses its
consequence `R_R` CS, which is what the entry (and this theorem) assume.  No further
generalization.  C2 comes from `isC2Ring_of_P_95_left`
(`DartLean/Slop/Injectivity/PInjectiveC2.lean`). -/

variable {R : Type u} [Ring R]

/-- Left mirror of **T_100348**: *left principally injective ∧ left CS ⟹ left continuous*. -/
theorem T_100348_left : P_95.left R ∧ P_110.left R → P_92.left R := fun ⟨hp, hcs⟩ =>
  (p92_left_iff R).mpr ⟨isCSRing_of_P_110 hcs, isC2Ring_of_P_95_left hp⟩

/-- **T_100348** (DaRT side codes `3 ∧ 3 ⟹ 3`): *right principally injective ∧ right CS ⟹ right
continuous*. -/
@[dart_ring_theorem]
theorem T_100348 : P_95.right R ∧ P_110.right R → P_92.right R :=
  T_100348_left (R := Rᵐᵒᵖ)

end DartLean
