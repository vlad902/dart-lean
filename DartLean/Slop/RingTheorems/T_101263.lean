module

public import DartLean.Slop.QuasiFrobenius.CountablePerfectHelpers
public import DartLean.RingProperties.P_149.Def
public import DartLean.RingProperties.P_20.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101263` — countable ∧ perfect (L) ∧ dual (R) ⟹ semiprimary

Ikeda–Nakayama (R) is not assumed: right duality alone realises every left-ideal "hyperplane" as
an annihilator, which is all the IN condition would be used for.

**Proof.**  No published source is known (Hajarnavis–Norton, *On dual rings and their modules*,
J. Algebra 93 (1985) 253–266, treat two-sided dual rings only).  The work is in `CountablePerfectHelpers.lean`, stated for left
ideals of `A = Rᵐᵒᵖ`: `J(A)` is T-nilpotent for reverse-order products, `A` is countable and every
left ideal `B` equals `l(r(B))`.  With `S_γ` the left Loewy series of `A`:

1. `r(S₁) ⊆ J` (`CountablePerfect.mem_jacobson_of_rAnn_socle`, lifting an idempotent).
2. Finite annihilator witnesses (`exists_finset_lAnn_le`) with `Q = S₁ = l(r(S₁))`: `S₁ = l(F)` for a
   finite `F ⊆ r(S₁)`.  The finitely many simple types of the semilocal ring (`exists_types`)
   supply the pigeonhole; duality realises each left ideal `H` maximal avoiding some `v` as `l(b)`
   (`real_of_dual`).
3. Then `y F ⊆ S_γ ⟹ y ∈ S_{1+γ}`, so `A = S_{1+λ}` where `A = S_{λ+1}`, `J ⊆ S_λ`; hence `λ` is
   finite and `J^{λ+1} = 0` (`isNilpotent_jacobson_of_one`).

Only the stated sides are used. -/

variable {R : Type u} [Ring R]

/-- **T_101263**: a countable left perfect right dual ring is semiprimary. -/
@[dart_ring_theorem]
theorem T_101263 : P_149 R ∧ P_82.left R ∧ P_91.right R → P_20 R := by
  rintro ⟨h149, h82, h91⟩
  have : Countable R := h149
  have : Countable Rᵐᵒᵖ := Countable.of_equiv _ MulOpposite.opEquiv
  have h : IsSemiprimaryRing Rᵐᵒᵖ :=
    CountablePerfect.isSemiprimaryRing_of_dual (RingProperty.right_op_of_left R h82) h91
  exact (SymmetricRingProperty.symmetric_iff' R P_20).mpr h

/-- The mirror of `T_101263`: a countable right perfect left dual ring is semiprimary. -/
theorem T_101263_mirror : P_149 R ∧ P_82.right R ∧ P_91.left R → P_20 R := by
  rintro ⟨h149, h82, h91⟩
  have : Countable R := h149
  exact CountablePerfect.isSemiprimaryRing_of_dual h82 h91

end DartLean
