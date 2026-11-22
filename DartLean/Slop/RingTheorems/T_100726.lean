module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.CSContinuous.CSSimpleInjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100726` — commutative ∧ Noetherian ∧ CS ⟹ simple-injective

**Proof** (this project's own; a search of DaRT's publications and the literature found no source
stating the rule).  Let `f : T → R` have simple image `R s`, `𝔪 = ann s`.
1. CS puts `R s` essentially inside a summand `D`, `R = D ⊕ D'`, `1 = d + d'` with `d`
   idempotent.  The ring `A = R ⧸ D' ≅ D` has the monolith `s̄`: for `y ∉ D'`, `y d ∈ D` is
   nonzero, so `R y d ⊇ R s`.
2. `A` is Noetherian with a monolith, hence Artinian local with `⊥` irreducible (every minimal
   prime `ann y` is associated and equals `ann (t y) = ann s̄`), hence Gorenstein of dimension `0`,
   i.e. self-injective (Mathlib PR 33380 `injective_of_isPrincipal`; classically Matsumura,
   *Commutative Ring Theory*, Thm 18.1 with `n = 0`).
3. `f` descends to `π(T) → A`, which is multiplication by `c̄`; then `f(x) = x · (d c)`.

See `DartLean/Slop/CSContinuous/CSSimpleInjectiveHelpers.lean`.  Only the CS condition for the minimal ideal
`R s` is used.  Noetherian cannot be dropped: `k[x₁, x₂, …]/(xᵢxⱼ (i ≠ j), xᵢ² − xⱼ²)` is local,
uniform (so CS) and not simple-injective. -/

variable {R : Type u} [Ring R]

/-- **T_100726** (side codes `0:1 ∧ 2:110 ∧ 2:64 ⟹ 2:107`): *commutative ∧ CS ∧ Noetherian ⟹
simple-injective.* -/
@[dart_ring_theorem]
theorem T_100726 : P_1 R ∧ P_110.left R ∧ P_64.left R → P_107.left R := by
  rintro ⟨h1, hCS, hN⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact CSSimpleInjective.P_107_left_of_isNoetherianRing hN hCS

/-- **T_100726, mirror** (`0:1 ∧ 3:110 ∧ 3:64 ⟹ 3:107`). -/
theorem T_100726_right : P_1 R ∧ P_110.right R ∧ P_64.right R → P_107.right R := by
  rintro ⟨h1, hCS, hN⟩
  have hc : IsMulCommutative R := h1
  exact RingProperty.right_of_isMulCommutative hc (T_100726 ⟨h1,
    (RingProperty.left_iff_right_of_isMulCommutative hc).mpr hCS,
    (RingProperty.left_iff_right_of_isMulCommutative hc).mpr hN⟩)

end DartLean
