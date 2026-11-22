module

public import DartLean.Slop.Valuation.DVRRefutations
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100494` — a ring with nonzero socle (on either side) is not a DVR

**Citation:** see `T_100494/CITE.yaml`.

Proof: let `m` be a minimal (left) ideal, `0 ≠ x ∈ m` and `ϖ` a uniformizer.  Then
`0 ≠ ϖ x ∈ m`, so `R ϖ x = m ∋ x`, i.e. `x = c ϖ x`; cancelling `x` in the domain gives
`c ϖ = 1`, so `ϖ` would be a unit.

**Strengthening.** DaRT's row has nonzero socle on both sides (side `1`); one side suffices
(side `4`).  The proof only uses "commutative domain with a nonzero non-unit". -/

variable {R : Type u} [Ring R]

/-- **T_100494** (DaRT side codes `4 ⟹ ¬0`): a ring with nonzero left or right socle is not a DVR. -/
@[dart_ring_theorem]
theorem T_100494 : P_100.left R ∨ P_100.right R → ¬ P_160 R := by
  intro h h160
  obtain ⟨hc, hdom, ϖ, hϖ0, hϖu, -⟩ := DVRRef.of_P_160 h160
  have hl : P_100.left R := h.elim id (RingProperty.left_iff_right_of_isMulCommutative hc).mpr
  obtain ⟨m, hm⟩ : ∃ m : Submodule R R, IsSimpleModule R m := by
    by_contra hno
    push Not at hno
    exact hl (eq_bot_iff.mpr (TauCeti.socle_le fun m hm => absurd hm (hno m)))
  have hat : IsAtom m := isSimpleModule_iff_isAtom.mp hm
  obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hat.1
  have hle : Ideal.span {ϖ * x} ≤ m :=
    (Ideal.span_singleton_le_iff_mem m).mpr (m.smul_mem ϖ hxm)
  have hne : Ideal.span {ϖ * x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h0
    rcases hdom _ _ h0 with h | h
    · exact hϖ0 h
    · exact hx0 h
  have heq : Ideal.span {ϖ * x} = m := (hat.le_iff.mp hle).resolve_left hne
  obtain ⟨c, hcx⟩ := Ideal.mem_span_singleton'.mp (heq ▸ hxm : x ∈ Ideal.span {ϖ * x})
  have h1 : (1 - c * ϖ) * x = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hcx, sub_self]
  rcases hdom _ _ h1 with h | h
  · exact hϖu (DVRRef.isUnit_of_mul_eq_one' hc (sub_eq_zero.mp h).symm)
  · exact hx0 h

end DartLean
