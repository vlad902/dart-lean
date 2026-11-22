module

public import DartLean.Slop.Socle.TopSimpleSocleHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100770` — top simple ∧ simple left socle ⟹ strongly connected ∧ stably finite

**Proof.**  The left socle `S` is a two-sided ideal and a simple left module, so
`Δ = End(_R S)` is a division ring (Schur) and right multiplication `ρ : R → Δᵐᵒᵖ`, `ρ(r) = (· r)`,
is a ring map with kernel `K = r(S)` (`KaschSISocle.ρ`).

1. `K ⊆ J(R)` (`TopSimpleSocle.ker_ρ_le_jacobson`): for `k ∈ K ∖ J` top simplicity gives
   `1 = ∑ sᵢ k tᵢ`, and then `s = ∑ (s sᵢ) k tᵢ = 0` for all `s ∈ S`, i.e. `S = 0`.
2. *Strongly connected.*  For `e = e²`, `ρ e` is an idempotent of a division ring, so `e ∈ K` or
   `1 - e ∈ K`; idempotents in `J(R)` vanish, so `e ∈ {0, 1}`.
3. *Stably finite.*  `R ⧸ K` embeds in `Δᵐᵒᵖ`, so it is stably finite, and `K ⊆ J(R)` lies in
   every maximal left ideal (`isStablyFiniteRing_of_forall_isMaximal`).

Only the left socle is used, and top simplicity only in step 1; without it the rule fails
(a directly irreducible ring with simple socle on both sides and infinitely many orthogonal
idempotents).  Uncited: own proof; no source found.
-/

variable {R : Type u} [Ring R]

/-- **T_100770** (matching `T_100770/LOG.yaml`, side codes `0 ∧ 2 ⟹ 0 ∧ 0`): *top simple ∧ simple
left socle ⟹ strongly connected ∧ stably finite*. -/
@[dart_ring_theorem]
theorem T_100770 : P_29 R ∧ P_98.left R → P_37 R ∧ P_42 R :=
  fun ⟨h29, h98⟩ => ⟨TopSimpleSocle.P_37_of_P_29_of_P_98_left h29 h98,
    TopSimpleSocle.P_42_of_P_29_of_P_98_left h29 h98⟩

/-- **T_100770, mirror** (side codes `0 ∧ 3 ⟹ 0 ∧ 0`). -/
theorem T_100770_mirror : P_29 R ∧ P_98.right R → P_37 R ∧ P_42 R := by
  rintro ⟨h29, h98⟩
  obtain ⟨h37, h42⟩ := T_100770 (R := Rᵐᵒᵖ) ⟨(P_29.symmetric_iff R).mp h29, h98⟩
  exact ⟨(P_37.symmetric_iff R).mpr h37, (P_42.symmetric_iff R).mpr h42⟩

end DartLean
