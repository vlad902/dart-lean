module

public import DartLean.Slop.FPF.FPFSemiprimeOre
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100737` — a semiprime right FPF ring is left Ore (Burgess)

**Source** (`T_100737/CITE.yaml`): W. D. Burgess, *On nonsingular right FPF rings*, Comm. Algebra
12 (14) (1984) 1729–1750, **Theorem 1.3** (p. 1736): "Let `R` be semiprime and right FPF with
`Q_r(R) = Q`.  Then `Q_ℓcℓ(R)` exists and `Q_ℓcℓ(R) = Q_ℓ(R) = Q_r(R) = Q`."

**Proof** (`DartLean/Slop/FPF/FPFSemiprimeOre.lean`).  A regular `s ∈ R` is right invertible in
`Q = Qˡ_max(R)`, and every `x ∈ Q` (here `x = s⁻¹ r`) has a right denominator `t ∈ R` that is a
unit of `Q` (`FPFSemiprimeOre.exists_isRightDenom_mul_eq_one`); then `r t = s (x t)` with `t`
regular.  The unit is found by Burgess's Pierce-stalk argument: by compactness of the Boolean
space of central idempotents it suffices to find one at each point `𝔪`; the stalk `Q / I_𝔪` is
semisimple (abelian decomposition of `Q`, Faith–Page 3.29), the image of `R` in it is semiprime
(Faith–Page 3.1A.2, Burgess 1.1) and has right denominators (Faith–Page 3.11G), and a Goldie-type
argument (`LocalGoldie.exists_left_inv`) replaces Goldie's theorem on the prime stalks.
-/

variable {R : Type u} [Ring R]

/-- **Burgess 1984, Thm 1.3, left-handed**: a semiprime left FPF ring is right Ore. -/
theorem P_94_right_of_P_11_of_P_79_left (h11 : P_11 R) (h79 : P_79.{u}.left R) :
    P_94.right R := by
  have hop : ∀ {x : Rᵐᵒᵖ}, x ∈ nonZeroDivisors Rᵐᵒᵖ ↔ x.unop ∈ nonZeroDivisors R := by
    intro x
    simp only [mem_nonZeroDivisors_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun y hy => MulOpposite.op_injective (h2 (MulOpposite.op y)
          (MulOpposite.unop_injective (by simpa using hy))),
        fun y hy => MulOpposite.op_injective (h1 (MulOpposite.op y)
          (MulOpposite.unop_injective (by simpa using hy)))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun y hy => MulOpposite.unop_injective (h2 y.unop
          (MulOpposite.op_injective (by simpa using hy))),
        fun y hy => MulOpposite.unop_injective (h1 y.unop
          (MulOpposite.op_injective (by simpa using hy)))⟩
  choose a ha b hab using FPFSemiprimeOre.exists_right_ore h11 h79
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : Rᵐᵒᵖ) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ MulOpposite.op (b r.unop s.val.unop (hop.mp s.property))
    oreDenom := fun r s ↦ ⟨MulOpposite.op (a r.unop s.val.unop (hop.mp s.property)),
      hop.mpr (ha r.unop s.val.unop (hop.mp s.property))⟩
    ore_eq := fun r s ↦ by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
      exact hab r.unop s.val.unop (hop.mp s.property) }⟩

/-- **T_100737**: semiprime ∧ right FPF ⟹ left Ore. -/
@[dart_ring_theorem]
theorem T_100737 : P_79.{u}.right R ∧ P_11 R → P_94.left R := fun ⟨h79, h11⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (P_94_right_of_P_11_of_P_79_left (R := Rᵐᵒᵖ)
      ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11) h79)

/-- Mirror of **T_100737**: semiprime ∧ left FPF ⟹ right Ore. -/
theorem T_100737_right : P_79.{u}.left R ∧ P_11 R → P_94.right R := fun ⟨h79, h11⟩ =>
  P_94_right_of_P_11_of_P_79_left h11 h79

end DartLean
