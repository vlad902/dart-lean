module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.Excellence.J2LCAnnihilator

@[expose] public section

universe u

namespace DartLean

/-! # `T_101280` — a J-2 linearly compact ring with ACC on annihilators is Noetherian

**Proof** (`DartLean/Slop/Excellence/J2LCAnnihilator.lean`).  `R` is commutative (J-2 is
commutative-only).  A linearly compact ring is semiperfect, so `R` is a finite product of local
rings `R ⧸ (1 - e)`, each J-2, linearly compact and with ACC on annihilators; take `R` local.
Put `N = 𝔪^ω = ⋂ₙ 𝔪ⁿ`.
1. `R ⧸ N` is Noetherian and `𝔪`-adically complete, and `N = 𝔪 N` (as for `T_101266`).
2. `N` lies in every prime `P`: `R ⧸ P` is a J-2 linearly compact domain, so `(𝔪/P)^ω = 0`.
   So `N` is nil, hence nilpotent by Herstein–Small (ACC on annihilators on both sides).
3. `N_P = P N_P` at every prime `P` (the DVR-layer argument behind `T_101266`, which needs no
   domain hypothesis), hence `(Nʲ)_P = P (Nʲ)_P`.
4. If `Nʲ⁺¹ = 0` with `j ≥ 1`, then `M = Nʲ` is killed by `N`, and by induction on the height
   of `P / N` in `R ⧸ N` every `M_P` is `0`: if `M_Q = 0` for all `Q ⊊ P`, each `y ∈ M` has
   `s Pᵏ y = 0` for some `s ∉ P`; ACC on annihilators makes `ann (Pᵏ)` stabilise at some `K`,
   so `Pᴷ M_P = 0 = M_P`.  At `P = 𝔪` this gives `M = 0`.  Descending, `N = 0`.

**Citation.**  No published source is known. -/

variable {R : Type u} [Ring R]

/-- **T_101280**: *J-2 ∧ linearly compact (left) ∧ ACC annihilator (left) ⟹ (left) Noetherian.* -/
@[dart_ring_theorem]
theorem T_101280 : P_134 R ∧ P_170.left R ∧ P_89.left R → P_64.left R := by
  rintro ⟨⟨hc, hJ⟩, hLC, hacc⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact J2LC.isNoetherianRing_of_isJ2_of_P_170_of_P_89 hJ hLC hacc

/-- Mirror of **T_101280** (the ring is commutative, so the sides agree). -/
theorem T_101280_right : P_134 R ∧ P_170.right R ∧ P_89.right R → P_64.right R := by
  rintro ⟨h134, hLC, hacc⟩
  have hc : IsMulCommutative R := h134.1
  refine (RingProperty.left_iff_right_of_isMulCommutative hc).mp (T_101280 ⟨h134, ?_, ?_⟩)
  · exact (RingProperty.left_iff_right_of_isMulCommutative hc).mpr hLC
  · exact (RingProperty.left_iff_right_of_isMulCommutative hc).mpr hacc

end DartLean
