module

public import DartLean.Slop.Distributive.QRingRefutations
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_175.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100499` — a ring with ACC on principal ideals (on either side) is not a ?-ring

**Citation:** none found (own argument, lemma (L1)).

Proof (`QRing.not_wellFoundedGT_principal`): all `ann p`, `0 ≠ p ∈ P`, lie in one maximal ideal
`M₀`; `P` is not maximal (`R` is not local), so pick `a ∈ M₀ ∖ P`.  Arithmeticity gives `a P = P`
(`InjectivityRules.exists_eq_mul_of_not_mem`), so from `0 ≠ p₀ ∈ P` one builds `pₖ = a pₖ₊₁` in
`P`.  The chain `p₀ R ⊆ p₁ R ⊆ ⋯` is strict: `pₖ₊₁ = c pₖ` would put `1 - c a ∈ ann pₖ₊₁ ⊆ M₀`.

**Strengthening.** DaRT's row has ACCP on both sides (side `1`); the theorem needs it on one side
only (side `4`), since a ?-ring is commutative.  The h-local clause of `P_175` is not used. -/

variable {R : Type u} [Ring R]

/-- **T_100499** (DaRT side codes `4 ⟹ ¬0`): a ring with ACC on principal left or on principal right
ideals is not a ?-ring. -/
@[dart_ring_theorem]
theorem T_100499 : P_88.left R ∨ P_88.right R → ¬ P_175 R := by
  rintro h ⟨hcomm, harith, ⟨P, hP0, hP, hmin, hch, -, -⟩, hnl⟩
  have hl : P_88.left R := h.elim id (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact QRing.not_wellFoundedGT_principal hP hmin hch
    ((P_159_iff_arithCriterion R).mp harith) hP0 hnl hl

end DartLean
