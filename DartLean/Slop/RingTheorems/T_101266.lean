module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.Excellence.J2LinearlyCompactDomain

@[expose] public section

universe u

namespace DartLean

/-! # `T_101266` — a J-2 linearly compact domain is Noetherian

**Proof** (`DartLean/Slop/Excellence/J2LinearlyCompactDomain.lean`).  `R` is commutative (J-2 is
commutative-only), a linearly compact domain, hence local (`J2LC.isLocalRing_of_P_170`).  Put
`I = 𝔪^ω = ⋂ₙ 𝔪ⁿ`.
1. `R ⧸ I` is `𝔪`-adically complete (linear compactness gives precompleteness), J-2, hence
   Noetherian (`J2Noetherian.isNoetherianRing_of_isJ2_of_isAdicComplete`).
2. `I = 𝔪 I`: `I/𝔪I` is a linearly compact `R/𝔪`-vector space, so finite-dimensional; then
   `R ⧸ 𝔪I` is Noetherian and Krull's intersection theorem in it gives `I ⊆ 𝔪I`
   (`J2LC.omegaIdeal_le_mul`).
3. A J-2 local domain with an ideal `I = 𝔪I` such that `R ⧸ I` is Noetherian and complete has
   `I = 0` (`J2LC.eq_bot_of_isJ2_of_le_maximalIdeal_mul`, no linear compactness).
So `𝔪^ω = 0` and `R ≅ R ⧸ I` is a Noetherian complete local ring
(`J2LC.isNoetherianRing_and_isAdicComplete_of_isJ2_of_P_170`).

The Lean core proves more than the row: `R` is also `𝔪`-adically complete.

**Citation.**  No published source is known for J-2 linearly compact domains. -/

variable {R : Type u} [Ring R]

/-- **T_101266**: *J-2 ∧ linearly compact (left) ∧ domain ⟹ (left) Noetherian.* -/
@[dart_ring_theorem]
theorem T_101266 : P_134 R ∧ P_170.left R ∧ P_8 R → P_64.left R := by
  rintro ⟨⟨hc, hJ⟩, hLC, hdom⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hdom
  exact J2LC.isNoetherianRing_of_isJ2_of_P_170_of_isDomain hJ hLC

/-- Mirror of **T_101266** (the ring is commutative, so the sides agree). -/
theorem T_101266_right : P_134 R ∧ P_170.right R ∧ P_8 R → P_64.right R := by
  rintro ⟨h134, hLC, hdom⟩
  have hc : IsMulCommutative R := h134.1
  refine (RingProperty.left_iff_right_of_isMulCommutative hc).mp (T_101266 ⟨h134, ?_, hdom⟩)
  exact (RingProperty.left_iff_right_of_isMulCommutative hc).mpr hLC

end DartLean
