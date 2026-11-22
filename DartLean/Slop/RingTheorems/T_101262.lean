module

public import DartLean.Slop.QuasiFrobenius.CountablePerfectHelpers
public import DartLean.RingProperties.P_149.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_20.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101262` — countable ∧ local ∧ perfect (L) ∧ IN (R) ⟹ semiprimary

**Proof.**  No published source is known.  The work is in `CountablePerfectHelpers.lean`, stated for left ideals
of `A = Rᵐᵒᵖ`: `J(A)` is T-nilpotent for reverse-order products (every nonzero left module has a
nonzero socle), `A` is local, countable and left IN.  With `S_γ` the left Loewy series of `A`:

1. `Soc(A) J = 0` (`CountablePerfect.socle_mul_jacobson`), so the least `ε` with `S_ε J ≠ 0` is
   `β + 1` with `β ≥ 1`.
2. `l(J) = S_β` (`lAnn_jacobson_le`): every left ideal maximal among those
   avoiding a `v ∈ S_{β+1} ∖ S_β` is `l(b)` for one `b` (the IN condition on `S_β + A v` and `H`).
3. Finite annihilator witnesses (`exists_finset_lAnn_le`): `S_β = l(F)` for a finite `F ⊆ J`.  Enumerate
   `r(S_β)`; a strictly decreasing chain `l(c₀,…,cₘ)` would give, by a diagonal choice in
   `A ⧸ S_β` and Zorn, a left ideal `H = l(b)` with `b` in the enumeration and yet not containing
   `l(c₀,…,c_b)`.
4. Then `y F ⊆ S_γ ⟹ y ∈ S_{β+γ}`, so `A = S_{β+λ}` where `A = S_{λ+1}`, `J ⊆ S_λ`; this forces
   `λ < β ω`, and the height drop `S_{β+δ} J ⊆ S_δ` gives `J^{n+1} = 0`
   (`isNilpotent_jacobson_of_add`).

Only the stated sides are used: IN on the right and perfect on the left of `R`.  Nontriviality is
not assumed (a local ring is nontrivial). -/

variable {R : Type u} [Ring R]

/-- **T_101262**: a countable local left perfect right IN ring is semiprimary. -/
@[dart_ring_theorem]
theorem T_101262 : P_149 R ∧ P_23 R ∧ P_82.left R ∧ P_106.right R → P_20 R := by
  rintro ⟨h149, h23, h82, h106⟩
  have : Countable R := h149
  have : Countable Rᵐᵒᵖ := Countable.of_equiv _ MulOpposite.opEquiv
  have : IsLocalRing Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_23).mp h23
  have h : IsSemiprimaryRing Rᵐᵒᵖ :=
    CountablePerfect.isSemiprimaryRing_of_local (RingProperty.right_op_of_left R h82) h106
  exact (SymmetricRingProperty.symmetric_iff' R P_20).mpr h

/-- The mirror of `T_101262`: a countable local right perfect left IN ring is semiprimary. -/
theorem T_101262_mirror : P_149 R ∧ P_23 R ∧ P_82.right R ∧ P_106.left R → P_20 R := by
  rintro ⟨h149, h23, h82, h106⟩
  have : Countable R := h149
  have : IsLocalRing R := h23
  exact CountablePerfect.isSemiprimaryRing_of_local h82 h106

end DartLean
